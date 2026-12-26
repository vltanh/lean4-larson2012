#!/usr/bin/env python3
"""Write the Challenge from its template and the library's definitions.

The Challenge may not import the library, so it repeats every definition that its statements use.
This script copies them word for word from the library and from the package `SetModel`, in dependency
order, into the template `palomar/Larson2012/Challenge.lean.in`, at the line `-- DEFINITIONS`, and
writes `palomar/Larson2012/Challenge.lean`. The list of definitions is `.lake/challenge_defs.tsv`,
which `scripts/ChallengeDefs.lean` writes.

Of the variables of a section, a definition keeps only those that it uses, and neighboring
definitions with the same variables share a section. The docstrings of `DOCSTRINGS` replace those of
the source.

    python3 scripts/make_challenge.py           # write the Challenge
    python3 scripts/make_challenge.py --check   # exit 1 if the Challenge is not up to date
"""

import re
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEMPLATE = ROOT / 'palomar/Larson2012/Challenge.lean.in'
CHALLENGE = ROOT / 'palomar/Larson2012/Challenge.lean'
LIST = ROOT / '.lake/challenge_defs.tsv'

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?(def|abbrev|structure|class|inductive|instance)\s+(\S+)')
NOTATION = re.compile(r'^@\[inherit_doc\] scoped (?:infix|prefix|notation)\S* ".*" => (\S+)$')
# A binder: `{x y : T}`, `(x : T)`, `[C V]`.
BINDER = re.compile(r'\{[^{}]*\}|\([^()]*\)|\[[^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*\]')
# The source of a definition: the lines `open ... in` and `variable ... in`, an optional docstring,
# and the rest.
SOURCE = re.compile(r'((?:(?:open|variable)\b[^\n]* in\n)*)(?:/--.*?-/\n)?(.*)', re.S)
# The directory of the modules of each root.
ROOTS = {'Larson2012': ROOT, 'SetModel': ROOT / '.lake/packages/SetModel'}

# Docstrings for definitions of the package `SetModel`, for a reader who has only the Challenge.
DOCSTRINGS = {
    'SetModel.DP': 'The predicate `P` is definable over `V` by a formula with parameters.',
    'SetModel.instMembership': 'Membership in a structure for the language of set theory.',
    'SetModel.instHasSubset': '`x ⊆ y`, for elements `x` and `y` of `V`.',
    'SetModel.instEmptyCollection': 'The empty set of `V`.',
    'SetModel.instUnion': 'The union `x ∪ y` of two sets of `V`.',
    'SetModel.instInter': 'The intersection `x ∩ y` of two sets of `V`.',
    'SetModel.instSDiff': 'The difference `x \\ y` of two sets of `V`.',
    'SetModel.recV': 'The operation `F` with `F(x) = H(x, F↾x)`, for a definable `H`.',
    'SetModel.recU': 'The function `F↾tc(x)`, for the operation `F` with `F(x) = H(x, F↾tc(x))` and a '
        'definable `H`.',
    'SetModel.recT': 'The operation `F` with `F(x) = H(x, F↾tc(x))`, for a definable `H`.',
    'SetModel.natRec': 'The operation `F` on the natural numbers with `F(0) = a` and '
        '`F(n + 1) = H(n, F(n))`, for a definable `H`.',
    'SetModel.Pr': 'The order `c ≤ a` of the stationary towers: `⋃ a ⊆ ⋃ c`, and `x ∩ ⋃ a ∈ a` for '
        'all `x ∈ c`.',
    'SetModel.chk': 'The name of the element `x` of the ground model: its value is `x`.',
    'SetModel.nm': 'The name given by a set `τ` of pairs of a name and a condition. For a generic '
        'filter `g`, its value is the set of the values of the names `c` with `⟨c, s⟩ ∈ τ` for some '
        '`s ∈ g`.',
    'SetModel.ev': 'The value of the name `t` for the set `g` of conditions: `x` for `t = chk x`, '
        'the set of the values of the `c` with `⟨c, s⟩ ∈ τ` for some `s ∈ g` for `t = nm τ`, and `∅` '
        'if `t` is not a name.',
    'SetModel.SatStep': '`s` satisfies the formula coded by `c` in `(M, ∈)`, where `g` gives the '
        'assignments that satisfy its parts. The codes `⟨0, ⟨i, j⟩⟩`, `⟨1, ⟨i, j⟩⟩`, `⟨2, ⟨a, b⟩⟩` '
        'and `⟨3, a⟩` stand for `x_i = x_j`, `x_i ∈ x_j`, `a → b` and `∀ x_n, a`, where `n` is the '
        'length of `s`. No `s` satisfies any other set `c`, so `∅` is a code for falsity. A variable '
        '`x_i` for which `s` has no value is read as `∅`.',
    'SetModel.Lv': 'The level `L_α(X)` of the constructible hierarchy over `X`: the union of the '
        'transitive closure of `{X}` and of the sets of definable subsets of `L_β(X)` for `β < α`.',
    'SetModel.InL': '`x` belongs to the class `L(X)`, the union of the levels `L_α(X)`: the least '
        'transitive class that contains the ordinals and `X` and satisfies ZF.',
    'SetModel.colP': 'The conditions of `Col(ω, <δ)`: the finite partial functions `p` from `δ × ω` '
        'to `δ` with `p(α, n) < α`.',
    'SetModel.colR': 'The order of `Col(ω, <δ)`: `q ≤ p` if `p ⊆ q`.',
    'SetModel.towerRel': 'The order `Pr` on the set `P` of conditions of a stationary tower.',
    'SetModel.Predense': '`A` is a predense subset of the set `P` of conditions of a stationary '
        'tower: every condition is compatible with an element of `A`.',
    'SetModel.IsWoodin': '`δ` is a **Woodin cardinal**: it is inaccessible, and for every `A ⊆ V_δ` '
        'there is `κ < δ` that is `l`-strong for `A` for all `l < δ`. This is witnessed by elementary '
        'embeddings `j : V_θ → N` with critical point `κ`, where `N` is transitive, `κ⁺ ≤ θ < δ`, '
        '`l < j(κ)`, `V_l ⊆ N` and `j(A ∩ V_κ) ∩ V_l = A ∩ V_l`. The domain `V_θ` contains the subsets '
        'of `V_κ` and the ordinals below `κ⁺`, so the extender derived from `j` gives an embedding of '
        'the universe with the same properties. The definition is equivalent to the one by functions '
        '`f : δ → δ`: there are `κ < δ` closed under `f` and `j : V → M` with critical point `κ` and '
        '`V_{j(f)(κ)} ⊆ M`.',
    'SetModel.IsGenExt': 'The model `W` of ZFC, with the embedding `i` of `V`, is the generic '
        'extension `V[G]`: `V` is a transitive class of `W`, the image of `G` is a set `g` of `W`, and '
        '`W` is the only transitive class of `W` that contains `V` and `g` and satisfies ZFC. That '
        '`W` satisfies ZFC is a separate assumption `[IsZFC W]` of the theorems.',
    'SetModel.IsFnOn': '`f` is a function of `V` whose domain belongs to `J`.',
    'SetModel.ultM': 'The collapse `M ⊆ W` of the generic ultrapower: the class of the values of '
        '`π` at the functions with domain in `J`.',
    'SetModel.IsJ': '`y` is the image `j(x)` of `x` under the generic embedding `j : V → M`: the '
        'value of `π` at a function with the constant value `x` on an element of `J`.',
}

SCOPE = re.compile(r'^(?:noncomputable )?(namespace|section)\b\s*(\S*)')


def path_of(module: str) -> Path:
    return ROOTS[module.split('.')[0]] / (module.replace('.', '/') + '.lean')


def module_order(modules: set[str]) -> list[str]:
    """The modules, each after the modules that it imports."""
    order, state = [], {}

    def visit(m: str) -> None:
        if m in state:
            return
        state[m] = True
        for line in path_of(m).read_text().splitlines():
            hit = re.match(r'^(?:public )?(?:meta )?import ((?:Larson2012|SetModel)\.\S+)', line)
            if hit:
                visit(hit.group(1))
        order.append(m)

    for m in sorted(modules):
        visit(m)
    return [m for m in order if m in modules]


def declarations(module: str, wanted: set[str]):
    """The wanted definitions of a module, in order, each with the context in which it is stated."""
    lines = path_of(module).read_text().splitlines()
    stack = [{'ns': '', 'name': '', 'ctx': []}]
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        # A docstring or a comment: its lines may begin like commands.
        if line.startswith('/-'):
            while '-/' not in lines[i]:
                i += 1
            i += 1
            continue
        scope = SCOPE.match(line)
        if scope:
            stack.append({'ns': scope.group(2) if scope.group(1) == 'namespace' else '', 'name': scope.group(2), 'ctx': []})
        elif re.match(r'^end\b', line) and len(stack) > 1:
            stack.pop()
        elif re.match(r'^(variable|open|universe)\b', line) and not line.rstrip().endswith(' in'):
            j = i + 1
            while j < len(lines) and lines[j].startswith('  '):
                j += 1
            stack[-1]['ctx'].append('\n'.join(lines[i:j]))
            i = j
            continue
        hit = DECL.match(line)
        if hit:
            ns = '.'.join(s['ns'] for s in stack if s['ns'])
            name = hit.group(2)
            full = name.removeprefix('_root_.') if name.startswith('_root_.') else (f'{ns}.{name}' if ns else name)
            if full in wanted:
                a = i
                while a > 0 and lines[a - 1].strip():
                    a -= 1
                    if lines[a].rstrip().endswith('-/'):
                        while not lines[a].startswith('/--'):
                            a -= 1
                b = i + 1
                while b < len(lines) and lines[b].strip():
                    b += 1
                ctx = [c for s in stack for c in s['ctx'] if not c.startswith('universe')]
                out.append((full, ns, ctx, '\n'.join(lines[a:b])))
        i += 1
    return out


def used_context(ctx: list[str], text: str) -> tuple[str, ...]:
    """The part of the context `ctx` that the definition `text` uses, in at most two lines.

    The definitions bind their implicit arguments other than `V` themselves, and none of them needs
    that `V` is countable. The Challenge does not compile if this is wrong for one of them.
    """
    opens = [name for c in ctx if c.startswith('open') for name in c.split()[1:]
             if not name.startswith('FirstOrder')]
    binders = [b for c in ctx if c.startswith('variable') for b in BINDER.findall(c)]
    code = re.sub(r'/-.*?-/', '', text, flags=re.S)
    kept: list[str] = []
    for b in binders:
        names, colon, kind = b[1:-1].partition(' : ')
        if b[0] == '[' and b != '[Countable V]' or names == 'V':
            kept.append(b)
        elif b[0] == '(':
            names = [x for x in names.split() if re.search(rf'(?<![\w.]){re.escape(x)}(?!\w)', code)]
            if names:
                kept.append(f'({" ".join(names)}{colon}{kind})')
    return tuple((['open ' + ' '.join(dict.fromkeys(opens))] if opens else [])
                 + (['variable ' + ' '.join(kept)] if kept else []))


def docstring(text: str) -> str:
    """A docstring with the lines filled to at most 100 characters."""
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False, break_on_hyphens=False)


def notations() -> dict[str, str]:
    """The notations of the library, by the name of the definition that they abbreviate."""
    out = {}
    for name, base in ROOTS.items():
        for path in sorted((base / name).rglob('*.lean')):
            for line in path.read_text().splitlines():
                hit = NOTATION.match(line)
                if hit:
                    out[hit.group(1)] = line
    return out


def definitions() -> str:
    rows = [r.split('\t') for r in LIST.read_text().splitlines() if r]
    wanted: dict[str, set[str]] = {}
    for kind, name, module in rows:
        if kind in ('def', 'inductive'):
            wanted.setdefault(module, set()).add(name)
        elif kind not in ('generated', 'constructor', 'recursor'):
            sys.exit(f'{name} ({module}) is a {kind}: the Challenge cannot repeat it')
    out, last, symbols = [], None, notations()
    for module in module_order(set(wanted)):
        found = declarations(module, wanted[module])
        missing = wanted[module] - {f[0] for f in found}
        if missing:
            sys.exit(f'{module}: no source found for {sorted(missing)}')
        for full, ns, ctx, text in found:
            head = (ns, used_context(ctx, text))
            if head != last:
                if last is not None:
                    out += ['end', ''] if last[0] == ns else ['end', f'end {last[0]}', '']
                out += [] if last is not None and last[0] == ns else [f'namespace {ns}']
                out += ['section', *head[1], '']
                last = head
            if full in DOCSTRINGS:
                head_lines, rest = SOURCE.match(text).groups()
                text = head_lines + docstring(DOCSTRINGS[full]) + '\n' + rest
            out += [text, '']
            symbol = symbols.get(full.removeprefix(f'{ns}.'))
            if symbol:
                out += [symbol, '']
    out += ['end', f'end {last[0]}']
    return '\n'.join(out)


def main() -> None:
    template = TEMPLATE.read_text()
    if template.count('-- DEFINITIONS\n') != 1:
        sys.exit('the template needs exactly one line `-- DEFINITIONS`')
    text = template.replace('-- DEFINITIONS\n', definitions() + '\n')
    if '--check' in sys.argv[1:]:
        if CHALLENGE.read_text() != text:
            sys.exit('the Challenge is not up to date: run python3 scripts/make_challenge.py')
        print('the Challenge is up to date')
        return
    CHALLENGE.write_text(text)
    print(f'{CHALLENGE.relative_to(ROOT)}: {len(text.splitlines())} lines')


if __name__ == '__main__':
    main()
