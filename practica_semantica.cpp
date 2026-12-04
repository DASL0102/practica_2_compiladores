#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

#include <llparser.hpp>

using namespace Designar;

enum class SemType
{
    Entero,
    Real
};

std::string to_string(SemType type)
{
    return type == SemType::Entero ? "entero" : "real";
}

Grammar make_grammar()
{
    Grammar g;
    g.set_start_symbol("P");

    g.add_production("P", Grammar::Sequence({"L"}));
    g.add_production("L", Grammar::Sequence({"S", "L"}));
    g.add_production("L", Grammar::Sequence());

    g.add_production(
        "S", Grammar::Sequence({"VAR", "ID", "COLON", "TYPE", "SEMI"}));
    g.add_production("S", Grammar::Sequence({"ID", "ASSIGN", "E", "SEMI"}));

    g.add_production("E", Grammar::Sequence({"T", "E'"}));
    g.add_production("E'", Grammar::Sequence({"PLUS", "T", "E'"}));
    g.add_production("E'", Grammar::Sequence());

    g.add_production("T", Grammar::Sequence({"F", "T'"}));
    g.add_production("T'", Grammar::Sequence({"TIMES", "F", "T'"}));
    g.add_production("T'", Grammar::Sequence());

    g.add_production("F", Grammar::Sequence({"LPAREN", "E", "RPAREN"}));
    g.add_production("F", Grammar::Sequence({"NUMI"}));
    g.add_production("F", Grammar::Sequence({"NUMR"}));
    g.add_production("F", Grammar::Sequence({"ID"}));

    return g;
}

Lexer make_lexer()
{
    const std::string nonzero = "(1|2|3|4|5|6|7|8|9)";
    const std::string digit = "(0|1|2|3|4|5|6|7|8|9)";
    const std::string letter =
        "(a|b|c|d|e|f|g|h|i|j|k|l|m|n|o|p|q|r|s|t|u|v|w|x|y|z|"
        "A|B|C|D|E|F|G|H|I|J|K|L|M|N|O|P|Q|R|S|T|U|V|W|X|Y|Z|_)";
    const std::string alnum =
        "(a|b|c|d|e|f|g|h|i|j|k|l|m|n|o|p|q|r|s|t|u|v|w|x|y|z|"
        "A|B|C|D|E|F|G|H|I|J|K|L|M|N|O|P|Q|R|S|T|U|V|W|X|Y|Z|_|"
        "0|1|2|3|4|5|6|7|8|9)";

    Lexer lexer;
    lexer.add_token("VAR", "var");
    lexer.add_token("TYPE", "entero|real");
    lexer.add_token("NUMR", "(0|" + nonzero + digit + "*)\\." + digit + "+");
    lexer.add_token("NUMI", "(0|" + nonzero + digit + "*)");
    lexer.add_token("ID", letter + alnum + "*");
    lexer.add_token("ASSIGN", "=");
    lexer.add_token("COLON", ":");
    lexer.add_token("SEMI", ";");
    lexer.add_token("PLUS", "\\+");
    lexer.add_token("TIMES", "\\*");
    lexer.add_token("LPAREN", "\\(");
    lexer.add_token("RPAREN", "\\)");
    lexer.add_token("WS", "( |\t|\n|\r)+");
    return lexer;
}

DynArray<Token> without_spaces(const Lexer& lexer, const std::string& input)
{
    DynArray<Token> all = lexer.tokenize(input);
    DynArray<Token> result;
    for (nat_t i = 0; i < all.size(); ++i)
    {
        if (all[i].name != "WS")
        {
            result.append(all[i]);
        }
    }
    return result;
}

class SemanticAnalyzer
{
public:
    void analyze(ParseTreeNode* p)
    {
        symbols.clear();

        if (p == nullptr || p->get_key().symbol != "P")
        {
            throw std::runtime_error(
                "Error semantico: raiz del arbol de analisis invalida.");
        }

        analyze_list(p->get_first_child());
    }

    const std::unordered_map<std::string, SemType>& get_symbols() const
    {
        return symbols;
    }

private:
    std::unordered_map<std::string, SemType> symbols;

    static SemType promote(SemType a, SemType b)
    {
        if (a == SemType::Real || b == SemType::Real)
        {
            return SemType::Real;
        }
        return SemType::Entero;
    }

    static SemType parse_type(const std::string& lexeme)
    {
        if (lexeme == "entero")
        {
            return SemType::Entero;
        }
        if (lexeme == "real")
        {
            return SemType::Real;
        }
        throw std::runtime_error(
            "Error semantico [incompatibilidad de tipos]: tipo desconocido '" +
            lexeme + "'.");
    }

    void analyze_list(ParseTreeNode* l)
    {
        if (l == nullptr || l->is_leaf())
        {
            return;
        }

        ParseTreeNode* s = l->get_first_child();
        ParseTreeNode* next_l = s->get_right_sibling();

        analyze_statement(s);
        analyze_list(next_l);
    }

    void analyze_statement(ParseTreeNode* s)
    {
        ParseTreeNode* first = s->get_first_child();

        if (first->get_key().symbol == "VAR")
        {
            ParseTreeNode* id_node = first->get_right_sibling();
            ParseTreeNode* colon_node = id_node->get_right_sibling();
            ParseTreeNode* type_node = colon_node->get_right_sibling();

            const std::string& name = id_node->get_key().lexeme;
            const std::string& type_lexeme = type_node->get_key().lexeme;

            if (symbols.find(name) != symbols.end())
            {
                throw std::runtime_error(
                    "Error semantico [declaracion doble]: la variable '" +
                    name + "' ya fue declarada.");
            }

            symbols.emplace(name, parse_type(type_lexeme));
            return;
        }

        if (first->get_key().symbol == "ID")
        {
            const std::string& name = first->get_key().lexeme;
            auto it = symbols.find(name);

            if (it == symbols.end())
            {
                throw std::runtime_error(
                    "Error semantico [nombre no declarado]: la variable '" +
                    name + "' no ha sido declarada.");
            }

            ParseTreeNode* assign_node = first->get_right_sibling();
            ParseTreeNode* expr_node = assign_node->get_right_sibling();

            SemType var_type = it->second;
            SemType expr_type = type_of_expr(expr_node);

            if (var_type == SemType::Entero && expr_type == SemType::Real)
            {
                throw std::runtime_error(
                    "Error semantico [incompatibilidad de tipos]: no se puede "
                    "asignar una expresion de tipo real a la variable '" +
                    name + "' de tipo entero.");
            }

            return;
        }

        throw std::runtime_error(
            "Error semantico: sentencia no reconocida en el arbol.");
    }

    SemType type_of_expr(ParseTreeNode* e)
    {
        ParseTreeNode* t = e->get_first_child();
        ParseTreeNode* e_prime = t->get_right_sibling();
        return type_of_expr_prime(e_prime, type_of_term(t));
    }

    SemType type_of_expr_prime(ParseTreeNode* e_prime, SemType inherited)
    {
        if (e_prime == nullptr || e_prime->is_leaf())
        {
            return inherited;
        }

        ParseTreeNode* plus_node = e_prime->get_first_child();
        ParseTreeNode* t = plus_node->get_right_sibling();
        ParseTreeNode* next_e_prime = t->get_right_sibling();

        SemType combined = promote(inherited, type_of_term(t));
        return type_of_expr_prime(next_e_prime, combined);
    }

    SemType type_of_term(ParseTreeNode* t)
    {
        ParseTreeNode* f = t->get_first_child();
        ParseTreeNode* t_prime = f->get_right_sibling();
        return type_of_term_prime(t_prime, type_of_factor(f));
    }

    SemType type_of_term_prime(ParseTreeNode* t_prime, SemType inherited)
    {
        if (t_prime == nullptr || t_prime->is_leaf())
        {
            return inherited;
        }

        ParseTreeNode* times_node = t_prime->get_first_child();
        ParseTreeNode* f = times_node->get_right_sibling();
        ParseTreeNode* next_t_prime = f->get_right_sibling();

        SemType combined = promote(inherited, type_of_factor(f));
        return type_of_term_prime(next_t_prime, combined);
    }

    SemType type_of_factor(ParseTreeNode* f)
    {
        ParseTreeNode* first = f->get_first_child();
        const std::string& sym = first->get_key().symbol;

        if (sym == "NUMI")
        {
            return SemType::Entero;
        }

        if (sym == "NUMR")
        {
            return SemType::Real;
        }

        if (sym == "ID")
        {
            const std::string& name = first->get_key().lexeme;
            auto it = symbols.find(name);

            if (it == symbols.end())
            {
                throw std::runtime_error(
                    "Error semantico [nombre no declarado]: la variable '" +
                    name + "' usada en una expresion no ha sido declarada.");
            }

            return it->second;
        }

        if (sym == "LPAREN")
        {
            return type_of_expr(first->get_right_sibling());
        }

        throw std::runtime_error(
            "Error semantico: factor no reconocido en el arbol.");
    }
};

struct TestCase
{
    std::string description;
    std::string code;
};

void run_test(const Lexer& lexer, const LLParser& parser, const TestCase& test)
{
    std::cout << "Prueba: " << test.description << "\n";
    std::cout << "  Entrada:   " << test.code << "\n";

    ParseTreeNode* tree = nullptr;

    try
    {
        DynArray<Token> tokens = without_spaces(lexer, test.code);
        tree = parser.parse(tokens);

        SemanticAnalyzer analyzer;
        analyzer.analyze(tree);

        std::cout << "  Resultado: Semanticamente valida\n";
        std::cout << "  Tabla de simbolos: { ";
        bool first = true;
        for (const auto& entry : analyzer.get_symbols())
        {
            if (!first)
            {
                std::cout << ", ";
            }
            std::cout << entry.first << " : " << to_string(entry.second);
            first = false;
        }
        std::cout << " }\n";
    }
    catch (const std::exception& ex)
    {
        std::cout << "  Resultado: Invalida\n";
        std::cout << "  Detalle:   " << ex.what() << "\n";
    }

    if (tree != nullptr)
    {
        ParseTreeNode::destroy_tree(tree);
    }

    std::cout << "\n";
}

int main()
{
    Grammar grammar = make_grammar();
    LLParser parser(grammar);
    Lexer lexer = make_lexer();

    const std::vector<TestCase> tests = {
        {"1) Declaracion entero + asignacion entera valida",
         "var x : entero; x = 2 + 3 * 4;"},
        {"2) Declaracion real + asignacion real valida",
         "var x : real; x = 2 + 3.5;"},
        {"3) Declaracion entero y real + asignaciones validas con variables",
         "var x : entero; var y : real; x = (2 + 3) * 4; y = x + 3.5;"},
        {"4) Declaracion doble (debe rechazarse)",
         "var x : entero; var x : real;"},
        {"5) Nombre no declarado en asignacion (debe rechazarse)",
         "var x : entero; y = 5;"},
        {"6) Nombre no declarado en expresion (debe rechazarse)",
         "var x : entero; x = 2 + z;"},
        {"7) Asignacion real a entero (debe rechazarse)",
         "var x : entero; x = 3.5;"},
        {"8) Promocion entero a real (valida)",
         "var x : real; x = 2 + 3;"},
    };

    for (const TestCase& test : tests)
    {
        run_test(lexer, parser, test);
    }

    return 0;
}
