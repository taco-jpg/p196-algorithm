"""Recognize retained Lean #check headers without rerunning Lean.

Callers must enforce frozen audit source, successful native return code, exact
endpoint/axiom inventory, and same-object provenance. This parser only recognizes
printed names, optional universe arguments, balanced binders, and a nonempty type.
It does not type-check Lean or replace any native gate.
"""
import re


def require(test, message):
    if not test:
        raise ValueError(message)


AXIOM_RECORD = re.compile(
    r"^'(?P<name>[^']+)'(?: depends on axioms:\s*\[(?P<axioms>[^\]]*)\]"
    r"| does not depend on any axioms)", re.M)
PAIRS = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}


def _skip_space(text, position):
    while position < len(text) and text[position].isspace():
        position += 1
    return position


def _binder_end(text, start):
    require(start < len(text) and text[start] in PAIRS, 'binder opener required')
    closing, quoted, position = [], False, start
    while position < len(text):
        char = text[position]
        if quoted:
            if char == '\\':
                position += 2
                continue
            if char == '"':
                quoted = False
        elif char == '"':
            quoted = True
        elif char in PAIRS:
            closing.append(PAIRS[char])
        elif char in PAIRS.values():
            require(closing and char == closing[-1], 'mismatched printed binder')
            closing.pop()
            if not closing:
                return position + 1
        position += 1
    raise ValueError('unterminated printed binder')


def parse_checked_headers(text, endpoints):
    require(endpoints and len(endpoints) == len(set(endpoints)), 'unique expected endpoints')
    records = list(AXIOM_RECORD.finditer(text))
    require([record['name'] for record in records] == list(endpoints),
            'ordered exact audit endpoint records')
    result, cursor = {}, 0
    for name, record in zip(endpoints, records):
        block = text[cursor:record.start()].strip()
        require(block.startswith(name), 'typed endpoint name missing: ' + name)
        position = len(name)
        if block[position:position + 2] == '.{':
            position = _binder_end(block, position + 1)
        position = _skip_space(block, position)
        while position < len(block) and block[position] in PAIRS:
            position = _skip_space(block, _binder_end(block, position))
        require(position < len(block) and block[position] == ':' and
                block[position:position + 2] not in {':=', '::'},
                'top-level printed type separator missing: ' + name)
        printed_type = block[position + 1:].strip()
        require(bool(printed_type), 'empty printed endpoint type: ' + name)
        result[name] = {'header_and_type': block,
                        'binders': block[len(name):position].strip(),
                        'printed_type': printed_type}
        cursor = record.end()
    require(not text[cursor:].strip(), 'unexpected trailing audit output')
    return result
