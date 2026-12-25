# Clockwing v0.8 syntax

Read [the guide](functions.md) for executable examples, inference rules, runtime faults and implementation limits. This grammar describes structured `.cw` modules. The [older task notation](language.md) has its own grammar and cannot be mixed into a function module.

Names and punctuation are case sensitive. Terminals appear in double quotes below. Square brackets around a production mean optional, braces mean repetition and `|` separates alternatives. Comma-separated lists may end in a trailing comma. The generic production `list(X)` can be empty, `items(X)` cannot.

## Declarations

```ebnf
program     = { declaration } [ entry ] EOF
declaration = "type" name "=" type ";"
            | "const" name [ ":" type ] "=" initial ";"
            | "enum" name "{" items(variant) "}"
            | "struct" name "{" items(field) "}"
            | function | library | import
library     = "module" name "{" { import | [ "export" ] function } "}"
import      = "import" name "." name [ "as" name ] ";"
variant     = name [ "(" type ")" ]
field       = name ":" type
function    = [ "shared" ] "fn" name [ dimension ] "(" list(field) ")" "->" type
              [ "budget" count "ops" ]
              [ "history" count ]
              { "requires" "{" expression "}" }
              { "ensures" "{" expression "}" }
              "{" { state } { predicate } { statement } "}"
predicate   = "invariant" "{" expression "}"
state       = "state" name ":" type "=" initial ";"
dimension   = "[" name "in" count "..=" count "]"
target      = name [ "[" count "]" ]
entry       = "entry" target [ ("every" | "sporadic") duration ]
              "deadline" duration [ "fresh" duration ] "fallback" initial ";"
type        = base { "?" }
base        = "bool" | "u8" | "i8" | "u16" | "i16" | "i32"
            | "int" "[" static "..=" static "]"
            | "[" type ";" count "]" | typeName
duration    = count ("us" | "ms" | "s")
count       = digits | static
static      = term { ("+" | "-") term }
term        = factor { ("*" | "/" | "%") factor }
factor      = digits | integerConstant | "-" factor | "(" static ")"
            | "len" "(" arrayConstant ")"
initial     = value(static)
literal     = value([ "-" ] digits)
value(X)    = X | "true" | "false" | constantName
            | label [ "(" value(X) ")" ]
            | "[" items(value(X)) "]" | "[" value(X) ";" count "]"
            | typeName "{" items(name [ ":" value(X) ]) "}"
            | "some" "(" value(X) ")" | "none" "(" type ")"
            | "(" value(X) ")"
digits      = digit { digit }
name        = letter { letter | digit | "_" }
list(X)     = [ items(X) ]
items(X)    = X { "," X } [ "," ]
```

At least one function is required. Constants, types and callees must be declared before use. A function sees declarations preceding its definition. The entry must name a declared function. There are no mutual or recursive calls. A duration permits whitespace before the unit.

A [named module](functions.md#publish-a-module) appears before the first top-level function or import. Earlier type and constant names are shared. Module names have their own namespace. Inside a module only imports and functions are permitted. At least one local function must have `export`. The tokens `module`, `import`, `as` and `export` are contextual and remain valid identifiers elsewhere.

An import binds one earlier explicit export in the current scope. An alias replaces the local spelling. An import cannot shadow a declaration, publish another module’s function, access the current module or depend on a later one. Functions enter scope only after their bodies. At a closing module brace all its short names leave scope. Source calls and the entry use an unqualified local name. Resolution precedes size selection. There are no wildcard imports or implicit file-based scopes.

A [size parameter](functions.md#reuse-a-function-across-buffer-sizes) denotes a different constant in each member of the declared family. Its name must be fresh. It is in scope from the parameter list to the end of the function. Its range must be nonempty and contain at most 32 consecutive members in 1 through 128. The module may contain at most 128 concrete functions after expansion. A family needs an explicit size at every call and entry. A size is a `count`, including the enclosing size parameter when in scope. It cannot depend on a runtime argument. Decimal spellings with leading zeros name the same member.

A [static expression](functions.md#calculate-types-and-budgets) can use earlier integer constants, a size parameter, and the length of an earlier array constant. Multiplication, division and remainder bind more tightly than addition and subtraction. Operators at one level associate to the left. Division truncates toward zero. Zero divisors and any intermediate result outside the signed 32-bit range are errors. A minus and its digits can form one literal, including `-2147483648`.

A `count` must be nonnegative and may have tighter limits at its use site. A bare decimal count can use all 32 unsigned bits. Parentheses and arithmetic use signed evaluation. A single time unit applies to the whole count, so `200 + 7 * 6us` denotes 242 µs. A complete duration after conversion must be in 1 through 4,294,967,295 µs. There is no unit conversion within an expression.

The modifier `shared` is recognized only immediately before `fn` in a declaration. It may follow `export` inside a module. Other uses of the word as a name are unchanged. A shared definition cannot contain `state` or `step`. [The reuse rule](sharing.md) allows identical operations to refer to one earlier register and keeps every check and assignment.

A [state invariant](invariants.md) requires at least one local `state`. It is a Boolean expression over the function’s own cells, earlier constants and size parameter. Builtins are allowed. User calls, body locals, arguments, `result` and `after` are unavailable. Each clause must hold at initialization and after every admitted call. The contextual keyword `invariant` still works as an identifier elsewhere.

A [history clause](history.md) takes a count in 0 through 16. The count excludes the current call. It bounds dependence of the final result fields on earlier arguments, conditional on successful execution throughout the common suffix. The word `history` remains an identifier elsewhere.

Constant declarations, state seeds and fallbacks accept static arithmetic inside values. Functional arguments, expected results and candidate values use literals. Their size arguments and repetition counts still use `count`. A record abbreviation `Point { x, y }` uses the values named `x` and `y`.

## Statements

```ebnf
block       = "{" { statement } "}"
statement   = ("let" | "var") name [ ":" type ] "=" expression ";"
            | "let" name [ ":" type ] "=" "step" call [ "restart" "if" expression ] ";"
            | name { selector } update expression ";"
            | conditional
            | "match" expression "{" items(case) "}"
            | "for" binder block
            | "while" expression "limit" count block
            | ("break" | "continue") ";"
            | "assert" expression ";"
            | "return" expression ";"
conditional = "if" expression block [ "else" (block | conditional) ]
case        = pattern "=>" block
pattern     = label [ "(" name ")" ] | "some" "(" name ")" | "none"
binder      = name "in" expression [ ".." expression ]
update      = "=" | "+=" | "-=" | "*=" | "/=" | "%="
selector    = "." name | "[" expression "]"
```

Parameters, state, locals, loop and reduction variables and pattern bindings cannot shadow a visible constant, size parameter or other live binding. Record field names have their own scope. A step introduces a private child by the name on the left. It must occur once, at function-body level, before a possible early return. A function with explicit state or child steps cannot be called as a pure expression. A bare call has no statement form. Bind the value or use it directly in an expression.

The optional [`restart if` clause](recovery.md) takes a Boolean expression in the caller’s scope. Evaluate it once after the arguments and before entering the child. A true value selects the initial state of this instance and all its descendants for the current call. A false value cannot cancel a restart inherited from a parent. The call always runs. `restart` remains available as an identifier elsewhere.

In a `match` statement every arm has a block, including `{}` for a case with no effect. In a `match` expression each arm supplies a value. Both forms evaluate the subject once, require every case exactly once and select by the original subject. There is no fallthrough between cases. Commas separate cases. A binding from `some(name)` is immutable and visible only inside that arm. Only the selected path can change state, transfer control or fail an assertion. Every path contributes to the static cost.

A binder evaluates the array expression or the two integer endpoints once. An array contributes its elements in order. The range `a..b` contributes each integer `i` in increasing order for which `a <= i && i < b`. On a given call, `a >= b` gives zero iterations. For an empty range, `all` gives `true`, `any` gives `false` and `sum` gives `0`. A reduction checks its body at every selected position, even when a Boolean result is already determined.

For expansion, subtract the inferred lower bound of `a` from the inferred upper bound of `b` in mathematical integers. The difference must be between 1 and 128 inclusive. A statically empty range such as `3..3` is rejected. An input-dependent range such as `0..count` where `count: int[0..=4]` is valid for a loop or reduction. Array construction requires every position to be present. The deadline check charges for the whole expansion.

Inside a loop, `continue;` advances to the next iteration and `break;` exits the innermost loop. A `return` ends the whole function. The checker still requires a return on the path after a loop, even when a programmer knows the body always returns. A statement immediately following an unconditional transfer in the same block is unreachable and rejected. A `while` condition must be false after the permitted iterations unless `break` or `return` has already ended the loop.

## Expressions

```ebnf
expression  = or
or          = and { "||" and }
and         = equality { "&&" equality }
equality    = ordering { ("==" | "!=") ordering }
ordering    = additive { ("<" | "<=" | ">" | ">=") additive }
additive    = product { ("+" | "-") product }
product     = unary { ("*" | "/" | "%") unary }
unary       = ("!" | "-") unary | primary { selector }
primary     = digits | "true" | "false" | name | "result"
            | label [ "(" expression ")" ]
            | "(" expression ")"
            | "[" items(expression) "]" | "[" expression ";" count "]"
            | typeName "{" items(initField) "}"
            | "none" "(" type ")" | call
            | "if" expression valueBlock "else" valueBlock
            | "match" expression "{" items(arm) "}"
            | ("all" | "any" | "sum" | "map") binder valueBlock
            | "fold" binder "with" name ":" type "=" expression valueBlock
valueBlock  = "{" expression "}"
label       = typeName "." name
arm         = pattern "=>" expression
initField   = name [ ":" expression ]
call        = callable "(" list(expression) ")"
callable    = target | "len" | "min" | "max" | "clamp" | "abs" | "get"
            | "checked_div" | "some" | "after" | "result"
```

Binary operators at one level associate to the left. Equality and inequality compare integers, Booleans or members of the same enumeration. Two members are equal if they have the same label and any value attached to that label is equal. Arrays compare element by element at equal lengths. Records must have the same declaration. Two optional values of compatible type are equal when both are absent or both carry equal payloads. These rules apply recursively. An implementation evaluates both operands and charges every component even if an earlier component already differs.

An `if` expression has values in both arms. A `match` expression covers one enumeration or an optional type, without duplicate arms. A case declared with a type takes exactly one constructor argument and requires one immutable name in its pattern. A case without a type takes neither an argument nor parentheses. For example, `Reply.Need(2)` matches `Reply.Need(n)` and `Reply.Full` matches `Reply.Full`. A record can carry multiple fields. The binding is a copy scoped to that arm, as is the `some` binding for an option. No arm can read an inactive field. These rules apply to both forms of `match`. The body of a reduction is an expression. `all`, `any` and `sum` introduce reductions when followed by a binder. The same lookahead distinguishes `map x in xs { x }` from a call like `map(xs)`. Those words remain available as ordinary function names elsewhere.

**Ordered folds.** In `fold x in source with z: T = seed { update }`, evaluate the source or its two endpoints in order, then evaluate the seed once. The seed must satisfy `T`. Visit each selected item in order, binding it to `x` and the current value to `z`. The body is a single expression. Both names are immutable, distinct, local to the body and cannot shadow a live name. The result of each update must satisfy `T` before it becomes the next value. An empty selection returns the seed. An inactive position preserves the current value and imposes no call obligation. All reserved positions must type-check. The first active failed call follows the enclosing fault rule. See [order, bounds and examples](folds.md).

The parser recognizes `fold` before a name and `in`. The delimiter `with` introduces the accumulator. Both words remain usable as ordinary names.

**Array construction.** In `map x in source { body }`, evaluate `source` once in the enclosing scope. For a range evaluate its start then its exclusive stop once. Positions follow array order or increasing integer order. Each body receives a fresh immutable binding `x` without shadowing a live name. It inherits the enclosing path condition. The binding ends before the next position. A body is an expression. It cannot perform a stateful step. Calls in a selected body must satisfy the callee’s requirements. An assertion fault follows the enclosing function’s fault rule. A returned `none` is a value.

Each position must have a literal true selection flag after expansion. A bound inferred to be a singleton may qualify. The current reader rejects correlated variable endpoints such as `n..n+4`. The result is a nonempty array with the same number of elements and a common element shape. The existing limit of 128 scalar fields and eight levels of array or record nesting applies to the whole result. The input, output and state layouts have separate byte limits.

Expansion charges one step per position plus the work of the body against the 8,192-step limit. An operation budget counts emitted instructions, including checks. The expression creates no runtime iterator, heap buffer or promise of parallel execution. The [ordered traversal proof](../proofs/Maps.lean) covers the independent reader. The [execution study](../research/maps.mjs) compares the generated programs to explicit indexed loops.

The parser distinguishes record constructors and enumeration labels by earlier declarations. A plain `result` denotes the function’s proposed return in a postcondition. In the same context `result(alias)` denotes the value returned by the direct child step named `alias`. The alias must be a single identifier. `after` requires the name of a state binding. Neither form permits inspection of a child’s private cells. Methods, mutation through a reference, arbitrary casts, dynamic dispatch and user-defined operators are outside this grammar.

## Test and project files

```ebnf
suite       = test { test } EOF
test        = "test" name "{" check { check } "}"
check       = "expect" invocation "==" literal ";"
            | "accept" invocation ";"
            | "refuse" invocation ";"
invocation  = [ name "." ] target "(" list(literal) ")"
```

An external invocation names a top-level function, a top-level import or a qualified public export. A qualified and an imported call to the same definition and size use the same instance. Module-local helpers cannot be called externally.

A test name must be unique within its `.cwt` file. A group begins with fresh instances. `expect` requires success and equality to a typed value. `accept` requires success, commits the call and ignores the result. `refuse` requires a failed precondition. None of these commands can inject state or suppress an assertion. The [counterexample reviewer](verification.md#check-a-counterexample) reads a single group of `accept` calls to the same instance.

A `.cwr` [simulation script](functions.md#simulate-timed-calls) takes one invocation per line. Optionally precede it with six unsigned integers and a vertical bar. A double slash introduces a comment. A `.cwp` project is a separate line-oriented format. Each content line is `source filename.cw`. For constraints on filenames and ordering see [multiple files](functions.md#multiple-files). Deployment manifests use `.cws`. They describe a [periodic system](systems.md) or an [event queue](events.md).

## Checking the reference

The [compiler parser](../src/compiler/functions/parse.rs) consumes tokens with line and column locations. The [Lean reader](../proofs/FunctionExpr.lean) starts from independently balanced token trees. [The conformance corpus](../research/frontends.py) compares acceptance, rejection and operation counts. This comparison alone cannot establish equal semantics. For a delivered program, the Lean proof reconstructs the source image and checks the concrete instruction list and emitted bytes. The two readers share a specification, so both can still implement an unintended rule.
