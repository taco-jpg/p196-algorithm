#!/usr/bin/env python3
"""Independent DATA-ONLY source/API review; never imports or executes Lean."""
import argparse
import hashlib
import json
import pathlib
import re

PACKET_PIN = {"bytes": 444228, "sha256": "49a778486a01b44b6abd2d99d7390ee3b38b5196ca200f553c039dd4dd472dd4", "git_blob": "eca72f176ffb3403ccc0304a75ca315cc77fd342"}
MODULE = "P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit"
SOURCE_PATH = "ElevenFiveFourMirroredPairedFirstExit.lean.txt"
ENDPOINTS = [MODULE + ".mirrored_pair_frontier_room", MODULE + ".mirrored_paired_first_non_nine"]
EXPECTED_CONTEXT = {
    "context/Foundation.lean.txt": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "context/SevenFiveReturn.lean.txt": "b0cfc3c7589385d5ddefdd7d0be7fbe9b3f7045eb14f85562eddcf0e1bde648e",
    "context/FourNineInlet.lean.txt": "4ef81c75d26a2e8b31dc2387660dbb22f9f7280b398ba5006042e01e0e6ac614",
    "context/MirroredNineTailStepR1.lean.txt": "152072307dd2ae7a9f0f7d0e016051362b1b6837d3e684be66c7dd3d48efd3f2",
    "context/MirroredNineTailStepR1.ImportedAudit.lean.txt": "37d96875dbab31d6b502a11f37382f64509e58ea921af156ad03c89597790b5a",
    "context/MirroredNineTailStepR1.original_intake_ledger.json": "b2fb89b2b5b9d89e1450ba9a13bc5250e5c66a53b28acb5ccbd84ed87b89e82b",
    "context/MirroredExitCenterR1.lean.txt": "3b8fabd5ed55fc19b5b8f6c9bf8714b7abed9230fc3623ef07298e703d4e62a6",
}


def pin(value):
    raw = value.encode("utf-8") if isinstance(value, str) else value
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(), "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def without_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and s[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if s[i] == "\n" else " ")
            i += 1
        elif s[i:i+2] == "--":
            end = s.find("\n", i)
            i = len(s) if end < 0 else end
        else:
            out.append(s[i])
            i += 1
    if depth:
        raise ValueError("Unclosed block comment")
    return "".join(out)


def declarations(source):
    clean = without_comments(source)
    matches = list(re.finditer(r"(?m)^(?:(private)\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z_0-9']*)\b", clean))
    result = {}
    for index, match in enumerate(matches):
        end = matches[index+1].start() if index+1 < len(matches) else len(clean)
        body = clean[match.end():end]
        stop = re.search(r"(?m)^#print axioms |^end ", body)
        if stop:
            body = body[:stop.start()]
        if match.group(2) == "def":
            header, proof = body.split(":=", 1)
        else:
            proof_marker = re.search(r"\s:=\s*by\b", body)
            if not proof_marker:
                raise ValueError("Expected theorem proof delimiter: " + match.group(3))
            header = body[:proof_marker.start()]
            proof = "by" + body[proof_marker.end():]
        result[match.group(3)] = {"private": bool(match.group(1)), "kind": match.group(2), "header": header.strip(), "body": proof.strip(), "raw": clean[match.start():match.end()] + body.rstrip()}
    return result


def split_header(header):
    binders, i = [], 0
    while i < len(header):
        while i < len(header) and header[i].isspace():
            i += 1
        if header[i] == ":":
            return binders, header[i+1:].strip()
        if header[i] != "(":
            raise ValueError("Expected explicit binder: " + header[i:i+100])
        start, depth = i + 1, 1
        i += 1
        while depth:
            depth += (header[i] == "(") - (header[i] == ")")
            i += 1
        group = header[start:i-1]
        names, ty = group.split(":", 1)
        for name in names.split():
            binders.append((name, ty.strip()))
    raise ValueError("Missing result colon")


TOKEN = re.compile(r"\s+|[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+|:=|[(){}\[\],;:→∀∃∧∨=≠≤≥<>+*/%\-]")
PRECEDENCE = {"→": 10, "∨": 20, "∧": 25, "=": 40, "≠": 40, "≤": 40, "≥": 40, "<": 40, ">": 40, "+": 60, "-": 60, "*": 70, "/": 70, "%": 70}
RIGHT_ASSOC = {"→", "∨", "∧"}


def lex(source):
    # The reviewed expressions have only single-line let values. An explicit
    # separator preserves their original layout boundary for this small parser.
    source = re.sub(r"(\blet\s+[A-Za-z_]\w*\s*:=[^\n]*)(\n|$)", r"\1;\2", source)
    tokens, pos = [], 0
    for match in TOKEN.finditer(source):
        if match.start() != pos:
            raise ValueError("Unsupported expression syntax: " + repr(source[pos:match.start()]))
        pos = match.end()
        if not match.group().isspace():
            tokens.append(match.group())
    if pos != len(source):
        raise ValueError("Unparsed expression suffix: " + source[pos:])
    return tokens


class Expression:
    def __init__(self, source):
        self.tokens = lex(source)
        self.i = 0

    def peek(self):
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def take(self, expected=None):
        token = self.peek()
        if expected is not None and token != expected:
            raise ValueError("Expected " + repr(expected) + ", got " + repr(token) + ": " + repr(self.tokens[max(0, self.i-5):self.i+10]))
        self.i += 1
        return token

    def atom_start(self):
        t = self.peek()
        return t == "(" or (t is not None and bool(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+", t)) and t not in {"let", "in"})

    def parse(self, minimum=0):
        t = self.take()
        if t == "(":
            left = self.parse()
            self.take(")")
        elif t in {"∀", "∃"}:
            names = []
            while self.peek() != ",":
                name = self.take()
                if not name or not re.fullmatch(r"[A-Za-z_]\w*", name):
                    raise ValueError("Only untyped quantifiers appear in the reviewed expressions")
                names.append(name)
            self.take(",")
            left = self.parse()
            for name in reversed(names):
                left = (t, name, left)
        elif t == "let":
            name = self.take()
            self.take(":=")
            value = self.parse()
            self.take(";")
            left = ("let", name, value, self.parse())
        elif t is not None and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+", t):
            left = ("id", t)
        else:
            raise ValueError("Expected expression atom: " + repr(t))
        while self.peek() is not None:
            if self.atom_start() and 90 >= minimum:
                left = ("app", left, self.parse(91))
                continue
            op = self.peek()
            precedence = PRECEDENCE.get(op, -1)
            if precedence < minimum:
                break
            self.take()
            rhs = self.parse(precedence if op in RIGHT_ASSOC else precedence + 1)
            left = (op, left, rhs)
        return left

    def whole(self):
        result = self.parse()
        if self.i != len(self.tokens):
            raise ValueError("Trailing tokens " + repr(self.tokens[self.i:]))
        return result


def parse_expr(s):
    return Expression(s).whole()


def apply(function, *arguments):
    out = ("id", function) if isinstance(function, str) else function
    for arg in arguments:
        out = ("app", out, ("id", arg) if isinstance(arg, str) else arg)
    return out


def flatten_application(e):
    args = []
    while e[0] == "app":
        args.append(e[2])
        e = e[1]
    return e, list(reversed(args))


def normalize(e, definitions, env=None, depth=0):
    if depth > 1000:
        raise ValueError("Unexpected recursive type expansion")
    env = {} if env is None else env
    if e[0] == "id":
        return env.get(e[1], e)
    if e[0] == "let":
        newenv = dict(env)
        newenv[e[1]] = normalize(e[2], definitions, env, depth+1)
        return normalize(e[3], definitions, newenv, depth+1)
    if e[0] in {"∀", "∃"}:
        newenv = dict(env)
        newenv.pop(e[1], None)
        return (e[0], e[1], normalize(e[2], definitions, newenv, depth+1))
    if e[0] == "app":
        head, args = flatten_application(e)
        args = [normalize(a, definitions, env, depth+1) for a in args]
        if head[0] == "id" and head[1] in definitions:
            names, body = definitions[head[1]]
            if len(args) >= len(names):
                local = dict(zip(names, args[:len(names)]))
                out = normalize(body, definitions, local, depth+1)
                for arg in args[len(names):]:
                    out = ("app", out, arg)
                return out
        out = normalize(head, definitions, env, depth+1)
        for arg in args:
            out = ("app", out, arg)
        return out
    return (e[0], *(normalize(x, definitions, env, depth+1) for x in e[1:]))


def conjunctions(expr):
    if expr[0] == "∧":
        return [expr[1]] + conjunctions(expr[2])
    return [expr]


def alpha(expr, bound=()):
    if expr[0] == "id":
        return ("bound", tuple(reversed(bound)).index(expr[1])) if expr[1] in bound else expr
    if expr[0] in {"∀", "∃"}:
        return (expr[0], alpha(expr[2], bound + (expr[1],)))
    return (expr[0], *(alpha(item, bound) for item in expr[1:]))


def render_source(c):
    decls = "\n".join("theorem " + d["name"] + "\n" + d["arguments"] + " :\n" + d["goal"] + " := by\n" + d["proof"].rstrip() + "\n" for d in c["declarations"])
    return c["header"] + "\n\n".join(x.rstrip() for x in c["definitions"].values()) + "\n\n" + c["copied_back_equation"].rstrip() + "\n\n" + c["private_helpers"].rstrip() + "\n\n" + decls + "\n" + "\n".join("#print axioms " + d["name"] for d in c["declarations"]) + "\n\nend " + c["module"] + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("packet")
    ap.add_argument("output")
    args = ap.parse_args()
    raw = pathlib.Path(args.packet).read_bytes()
    packet = json.loads(raw)
    checks = []
    def check(name, value, details=None):
        row = {"name": name, "passed": bool(value)}
        if details is not None:
            row["details"] = details
        checks.append(row)
        if not value:
            raise AssertionError(json.dumps(row, ensure_ascii=False))
    check("exact immutable packet", pin(raw) == PACKET_PIN, pin(raw))
    check("packet source-only status", packet["status"] == "SOURCE_ONLY_UNCOMPILED")
    check("packet full2 / 12,20 arguments", packet["full_endpoints"] == 2 and packet["argument_counts"] == [12, 20])
    check("packet module", packet["module"] == MODULE)
    check("complete 23-file inventory", len(packet["files"]) == 23)
    files = {}
    for path, descriptor in packet["files"].items():
        files[path] = descriptor["content"]
        actual = pin(files[path])
        for key in ("bytes", "sha256", "git_blob"):
            check("file " + key + ": " + path, actual[key] == descriptor[key])
    for path, sha in EXPECTED_CONTEXT.items():
        check("independently held context: " + path, pin(files[path])["sha256"] == sha)
    source, audit = files[SOURCE_PATH], files["ImportedAudit.lean.txt"]
    check("draft-to-freeze source unchanged", pin(source) == {"bytes": 12282, "sha256": "67ad9fc21a74b226a2967494ae3b3f820506de07871ef16956e92aee3f4f13a1", "git_blob": "155f5444217b9e783f641023913beb0f75d88469"})
    check("exact full2 audit", pin(audit) == {"bytes": 6714, "sha256": "69e9f46808d28ea41e52071747a51257cd812f7151a5c57eaea821b2e464ea48", "git_blob": "19ca3a600b3bd0babd8c994232731b5a8fe95a33"})
    c, endpoints, api, provenance = [json.loads(files[x]) for x in ("CONSTRUCTION.json", "ENDPOINTS.json", "API_MAP.json", "PROVENANCE.json")]
    check("source independently reconstructed from full construction", render_source(c) == source)
    for label, metadata in (("construction", c), ("endpoint metadata", endpoints)):
        check(label + " source binding", metadata["source"] == pin(source))
        check(label + " audit binding", metadata["audit"] == pin(audit))
        check(label + " exact endpoint names", metadata["endpoints"] == ENDPOINTS)
        rendered = metadata["audit_header"] + "\n".join(metadata["type_examples"]) + "\n" + "\n".join("#print axioms " + x for x in metadata["endpoints"]) + "\n"
        check(label + " literal audit renderer", rendered == audit)
        alternate = metadata["audit_header"] + "\n\n".join(x.rstrip() for x in metadata["type_examples"]) + "\n\n" + "\n".join("#print axioms " + x for x in metadata["endpoints"]) + "\n"
        check(label + " trimmed audit renderer", alternate == audit)
    decl = declarations(source)
    definitions = {}
    for name, value in decl.items():
        if value["kind"] == "def":
            binders, _ = split_header(value["header"])
            definitions[name] = ([n for n, _ in binders], parse_expr(value["body"]))
    check("seven public predicate definitions", len(definitions) == 7)
    public = [name for name, value in decl.items() if value["kind"] == "theorem" and not value["private"]]
    check("only the two intended public theorems", public == [e.rsplit(".", 1)[1] for e in ENDPOINTS])
    check("sole literal import", re.findall(r"(?m)^import (\S+)$", source) == ["P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn"])
    check("literal import metadata", endpoints["imports"] == re.findall(r"(?m)^import (\S+)$", source))
    for option in ["autoImplicit false", "Elab.async false", "maxRecDepth 100000", "maxHeartbeats 4000000"]:
        check("source option " + option, source.count("set_option " + option) == 1)
        check("audit option " + option, audit.count("set_option " + option) == 1)
    clean = without_comments(source)
    for pattern in [r"\bsorry\b", r"\badmit\b", r"(?m)^\s*axiom\s", r"\bunsafe\b", r"\bimplemented_by\b", r"\bextern\b", r"\bnative_decide\b", r"\bby_contra\b"]:
        check("no unreviewed trust/tactic syntax " + pattern, not re.search(pattern, clean))
    check("two source axiom queries", re.findall(r"(?m)^#print axioms (\S+)$", source) == public)
    check("two full audit examples", len(re.findall(r"(?m)^example$", audit)) == 2)
    check("two qualified audit axiom queries", re.findall(r"(?m)^#print axioms (\S+)$", audit) == ENDPOINTS)
    full_types = []
    for index, endpoint in enumerate(public):
        value = decl[endpoint]
        source_binders, source_goal = split_header(value["header"])
        example = endpoints["type_examples"][index]
        ex_header, ex_proof = re.split(r"\s:=\s*by\b", example.removeprefix("example"), maxsplit=1)
        audit_binders, audit_goal = split_header(ex_header)
        check(endpoint + " exact explicit argument count", len(source_binders) == [12, 20][index])
        check(endpoint + " audit binder names/order", [x[0] for x in source_binders] == [x[0] for x in audit_binders])
        check(endpoint + " recorded call order", c["declarations"][index]["call_arguments"].split() == [x[0] for x in source_binders])
        for (name, source_type), (_, audit_type) in zip(source_binders, audit_binders):
            check(endpoint + " independently expanded binder " + name, normalize(parse_expr(source_type), definitions) == normalize(parse_expr(audit_type), definitions))
        expanded_source_goal = normalize(parse_expr(source_goal), definitions)
        expanded_audit_goal = normalize(parse_expr(audit_goal), definitions)
        check(endpoint + " independently parsed full literal result", expanded_source_goal == expanded_audit_goal)
        check(endpoint + " no abbreviated own predicate in literal type", not re.search(r"\bMirrored\w+", ex_header))
        check(endpoint + " qualified proof call", ENDPOINTS[index] + " " + " ".join(n for n, _ in source_binders) in ex_proof)
        check(endpoint + " declaration argument bytes equal construction", c["declarations"][index]["arguments"].strip() + " :\n" + c["declarations"][index]["goal"] == value["header"])
        check(endpoint + " complete proof equal construction", value["body"] == "by\n" + c["declarations"][index]["proof"].rstrip())
        full_types.append({"endpoint": ENDPOINTS[index], "argument_names": [x[0] for x in source_binders], "literal_example": example, "normalized_type_sha256": pin(json.dumps([[(n, normalize(parse_expr(t), definitions)) for n, t in source_binders], expanded_source_goal], ensure_ascii=False, separators=(",", ":")))["sha256"]})
    supplier = declarations(files["context/SevenFiveReturn.lean.txt"])
    supplier_binders, supplier_goal = split_header(supplier["physical_eight_seventeen_nine_pair"]["header"])
    check("supplier exact 23-argument physical API", len(supplier_binders) == 23)
    check("complete supplied pair is literal current profile", normalize(parse_expr(supplier_goal), definitions) == normalize(definitions["MirroredPairProfile"][1], definitions))
    check("profile byte-for-byte supplier goal", decl["MirroredPairProfile"]["body"] == supplier_goal.strip())
    check("copied helper source/provenance", decl["back_equation"]["raw"].strip() == files["copied/back_equation.lean.txt"].strip())
    check("copied helper exact supplier declaration", decl["back_equation"]["raw"].strip() == supplier["back_equation"]["raw"].strip())
    check("back helper original pin", pin(files["copied/back_equation.lean.txt"]) == provenance["copied_helper"]["original"])
    foundation = files["context/Foundation.lean.txt"]
    for token in ["| 0 => 0", "| i + 1 => (q i + carry q i) / 10", "theorem folded_carry_transition"]:
        check("Foundation actual carry API " + token, token in foundation)
    mirror = declarations(files["context/MirroredNineTailStepR1.lean.txt"])
    _, mirror_goal = split_header(mirror["mirrored_nine_run_has_first_exit"]["header"])
    selected_body = normalize(parse_expr(mirror_goal), {}, {"q": normalize(apply("MirroredThirdRow", "u", "L"), definitions), "i": ("id", "start")})
    check("accepted Q supplier returns same selected existential", selected_body[0] == "∃" and selected_body[1] == "j")
    old_selected = normalize(selected_body[2], {}, {"j": ("id", "selected")})
    selected_at_j = normalize(apply("MirroredSelectedExit", "u", "L", "start", "selected"), definitions)
    check("all eleven selected-Q fields are exact accepted result", alpha(old_selected) == alpha(selected_at_j))
    check("selected certificate eleven outer conjuncts", len(conjunctions(selected_at_j)) == 11)
    ledger = json.loads(files["context/MirroredNineTailStepR1.original_intake_ledger.json"])
    old = ledger["accepted_import"]
    check("old Mirror full16 ledger status", ledger["status"] == "PASS_FULL16_ORIGINAL_SOURCE_OBJECT_RECEIPTS_FULL_TYPES")
    check("old Mirror actual accepted carrier", old["carrier_commit"] == "778ecd9378b6e498afc18a7f20ad2d760a473aa1")
    check("old Mirror original run", old["workflow_run"] == "51849564049")
    check("old Mirror exact source pin", old["source"]["sha256"] == pin(files["context/MirroredNineTailStepR1.lean.txt"])["sha256"])
    check("old Mirror exact full2 audit pin", old["module_files"]["ImportedAudit.lean"]["sha256"] == pin(files["context/MirroredNineTailStepR1.ImportedAudit.lean.txt"])["sha256"])
    check("old Mirror expected literal source", old["expected_source_sha256"] == old["source"]["sha256"])
    check("old Mirror expected full2 audit", old["expected_audit_sha256"] == old["module_files"]["ImportedAudit.lean"]["sha256"])
    check("old Mirror accepted endpoint type still literal", old["expected_type_examples"][1] in files["context/MirroredNineTailStepR1.ImportedAudit.lean.txt"])
    point = normalize(apply("MirroredNinePoint", "u", "L", "j"), definitions)
    check("nine point retains ten conjuncts", len(conjunctions(point)) == 10)
    frame = normalize(apply("MirroredPairFrame", "e", "u", "E", "L", "k"), definitions)
    check("pair frame retains eight conjuncts", len(conjunctions(frame)) == 8)
    stop = normalize(apply("MirroredPairedStop", "e", "u", "E", "L", "k", "selected", "n"), definitions)
    stop_fields = conjunctions(stop)
    check("stop retains seven outer conjuncts", len(stop_fields) == 7)
    final_body = decl["mirrored_paired_first_non_nine"]["body"]
    frontier_body = decl["mirrored_pair_frontier_room"]["body"]
    proof_checks = {
        "frontier excludes actual p=E": "have hEnd : p≠E := by" in frontier_body,
        "frontier exact reflected equation": "back_equation u L E hu hp" in frontier_body,
        "frontier reflected indices reduce to 1 and 0": "have hOne : L-E=1 := by omega" in frontier_body and "have hZero : L-(E+1)=0 := by omega" in frontier_body,
        "frontier exact forward recurrence": "have hForward : carry u (E+1)=(u E+carry u E)/10 := rfl" in frontier_body,
        "frontier retains actual nongrowth": "simpa only [hLE] using hU0" in frontier_body,
        "frontier same quotient contradiction": "u E/10=1 := hBack.symm.trans hBackOne" in frontier_body and "u E/10=0 := hForward.symm.trans hForwardZero" in frontier_body,
        "frontier excludes p+1=E without Nat predecessor assumption": "have hPenultimate : p+1≠E := by" in frontier_body and "E-1" not in frontier_body,
        "frontier T-low2 is actual same carry": "simpa only [hIndex] using hTB" in frontier_body and "rw [hTTwo] at hZero" in frontier_body,
        "original selected prefix projection exactly ten tails": "hSelected" + ".2"*10 in final_body,
        "finite distance is natural-number rank": "selected-(b+1)=d" in final_body and "induction d using Nat.strong_induction_on" in final_body,
        "every recursive frontier is below original L": "Nat.lt_of_le_of_lt hCursor hInside" in final_body,
        "room internally derived at actual frontier": "u E L (b+1) hu hLE hp hU0 hUL hUB hTB hTTwo" in final_body,
        "U9 is internally decided": "by_cases hUNine : u (b+1)=9" in final_body,
        "supplier invocation retains exact 23 arguments": "e u E L b he hu hLE heg heu hRoom hEPrevious hELow\n            hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine" in final_body,
        "two Q9 values use fourth point conjunct": "hFirst.2.2.2.1" in final_body and "hSecond.2.2.2.1" in final_body,
        "same selected excludes both Q9 positions": "(b+1) selected hCursor hExitNotNine hFirstQ hSecondQ" in final_body,
        "rank strictly drops before recursive call": "rank_drops_two selected b d hSize hNextBefore" in final_body,
        "recursive actual frontier advances by two": "ih (selected-((b+2)+1)) hDrop (b+2) rfl hNextFrame" in final_body,
        "selected start bound advances by same two": "hNextBefore (advance_start start b hFrom)" in final_body,
        "same final stop index is shifted exactly": "rw [shifted_pair_index b n]" in final_body,
        "current entire pair retained at record zero": "exact ⟨hAt,hRoom,previous_pair_before_selected b selected hNextBefore,hPair⟩" in final_body,
        "earlier pair indices shifted exactly": "simpa only [Nat.succ_eq_add_one,shifted_pair_index b r] using hOld" in final_body,
        "both newly certified prior columns retained": "by_cases hFirstIndex : j=b+1" in final_body and "by_cases hSecondIndex : j=b+2" in final_body,
        "later prior points obtained from same recursive stop": "(beyond_two_columns b j hLower hFirstIndex hSecondIndex) hUpper" in final_body,
        "stopping branch has n zero and actual U non9": "refine ⟨0,?_⟩" in final_body and "refine ⟨hAt,hCursor,hRoom,hUNine,?_,?_,?_⟩" in final_body,
        "no invented zero-index pair": "False.elim ((Nat.not_lt_zero r) hr)" in final_body,
        "empty initial open interval discharged": "False.elim (empty_initial_interval b j hLower hUpper)" in final_body,
        "same selected equality retains all 10/11/14 values": "Or.inr ⟨hEqual,by simpa only [hEqual] using hExitCases⟩" in final_body,
        "strict stop uses original full prefix": "Or.inl ⟨hStrict,hPrefix (b+1) hFrom hStrict⟩" in final_body,
        "whole selected witness returned unchanged": "exact ⟨hSelected,hgo (selected-(k+1)) k rfl hFrame hBefore hStart⟩" in final_body,
    }
    for name, value in proof_checks.items():
        check(name, value)
    generic_binders, _ = split_header(decl["mirrored_paired_first_non_nine"]["header"])
    generic_names = [name for name, _ in generic_binders]
    check("no extra public U9 or second-column guard", generic_names == "e u E L start k selected he hu hLE heg heu hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected".split())
    check("actual T-low2 retained publicly", dict(generic_binders)["hTTwo"] == "carry (nextColumns u L) 2=1")
    check("no public room premise", "hRoom" not in generic_names)
    check("no A-row or A-base hypothesis", not re.search(r"\b(?:a|A|base|A_base)\b", decl["mirrored_paired_first_non_nine"]["header"]))
    check("direct supplier remains source-only", api["direct_supplier"]["status"].startswith("SOURCE_ONLY"))
    check("actual caller explicitly separate", "Separate" in api["actual_caller_status"])
    check("source/audit review makes no native claim", all(api["actions"][name] == 0 for name in ["native_runs", "provider_original_reads", "ref_mutations", "main_writes", "accepted_old_recompiles"]))
    findings = [
        {"id": "independence", "finding": "Direct authored the new generic bridge. Verification Route independently read the entire source, literal audit, exact 81c supplier and accepted Mirror certificate. No self-review claim is made for earlier project work."},
        {"id": "scope", "finding": "This is a U-layer finite paired first-non9 bridge. The existing Q-layer first-exit theorem is a separately accepted supplier of the unchanged selected certificate, not a new proof target."},
        {"id": "last-column", "finding": "At p=E, L=E+1 makes reflected indices 1 and 0. The reflected equation with actual carry0=0 and U-back=1 forces U_E/10=1. The forward equation with U-low=0 and terminal nongrowth forces the same quotient=0. This excludes the last position without an extra scalar census."},
        {"id": "penultimate", "finding": "At p+1=E, L-p=2. Actual T-back=0 contradicts actual T-low2=1. Using p+1=E avoids an unsupported natural-number predecessor identity at E=0."},
        {"id": "room", "finding": "p<L=E+1 plus the two excluded boundary equalities yields p+1<E. The recursive frontier obtains p<L from p<=selected<L, so no room premise is added."},
        {"id": "pair-api", "finding": "The exact 23-argument physical_eight_seventeen_nine_pair call preserves the actual E/U rows, widths, agreement, three nongrowths, matched E frame, six entry cuts and internal U_p=9 branch. No second U9 premise is added."},
        {"id": "whole-pair", "finding": "MirroredPairProfile is the complete literal supplier result: both ten-field nine points, all four carry bounds at each E profile, actual balances, growth identity, matching carries and both E1/10 and E8/17 alternatives."},
        {"id": "next-frame", "finding": "The second full nine point supplies outgoing low010/back101; its E value and matching low/back equation supply the exact next frame at k+2. Every other supplier field remains in the retained pair record."},
        {"id": "same-selected", "finding": "The eleven-field selected-Q certificate is independently normalized from the existing accepted Mirror existential body. All six exit cuts, previous Q9, bounds, 10/11/14 alternatives and the complete prior Q9 interval are retained."},
        {"id": "two-columns", "finding": "Both supplied Q positions are9, while the same selected Q value is10,11 or14. Together with p<=selected this gives p+2<=selected; it is not an assumption about a different exit witness."},
        {"id": "rank", "finding": "The strong-induction rank is selected-(b+1). The derived b+3<=selected avoids subtraction saturation and makes selected-((b+2)+1) strictly smaller. This is a finite interval argument, not A-base descent or orbit induction."},
        {"id": "index", "finding": "The shift k+2*(n+1)=(k+2)+2*n preserves the same final stop. The zero prior-pair record keeps the entire current pair; successor records use the same exact shift."},
        {"id": "prior-points", "finding": "Every column strictly between k and stop has the full ten-field nine point. The two current columns are explicit; all later ones come from the recursive result with the unchanged upper endpoint."},
        {"id": "stop", "finding": "The stopping index is exactly k+2*n+1, with the entry frame, stop<=selected, stop+1<E and U_stop!=9. It is first in the specified open interval because all earlier points have U=9."},
        {"id": "alternatives", "finding": "A strict stop retains Q_stop=9 from the original prefix. Equality retains the same selected 10/11/14 alternative. No center exception or equality case is removed."},
        {"id": "full-audit", "finding": "Both public headers, all12/20 explicit binders and full results were parsed independently from actual source bytes. A separate small expression parser unfolded seven definitions, substituted local lets and compared each expanded binder/result with the literal full2 audit."},
        {"id": "helper", "finding": "The sole copied carry helper is byte-exact to the 81c helper after documented separator trimming. Its actual Foundation folded transition and carry recurrence are present. The remaining private lemmas are small linear arithmetic or conjunction transport."},
        {"id": "trust", "finding": "No sorry, admit, custom axiom, unsafe/extern/native_decide or unsupported by_contra appears. Both endpoint axiom queries and strict options are present. This does not substitute for future compiler, same-object replay and full audit receipts."},
        {"id": "old-custody", "finding": "The exact historical full16 Mirror ledger binds its original run, accepted carrier, source and full2 audit. No original acquisition, old proof stage or fresh binary validation was performed for this review."},
        {"id": "imports", "finding": "The literal import is SevenFiveReturn, then FourNineInlet, accepted InletCore and Foundation. Physical4 admission for the first two is a separate controller gate. Mirror is certificate provenance, not a literal import of this generic source."},
        {"id": "claims", "finding": "The conclusion asserts no complete-word realization, global contradiction, actual196 solution, center strengthening or A-base decrease. The separate actual caller is outside this generic review."},
        {"id": "execution", "finding": "Only Python data hashing, expression parsing and deterministic text checks were executed. No Lean/compiler/checker/object replay, provider-original fetch, branch/ref update or acceptance publication was performed."},
    ]
    report = {"schema": "p196-independent-mirrored-paired-first-non9-source-review-v1", "status": "PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY", "reviewer": "/root/verification_route", "source_author": "/root/direct196_frontier", "packet": PACKET_PIN, "module": MODULE, "source": pin(source), "audit": pin(audit), "full_endpoints": 2, "endpoints": ENDPOINTS, "argument_counts": [12, 20], "checks": len(checks), "results": checks, "findings_count": len(findings), "findings": findings, "complete_public_types": full_types, "file_inventory": {name: pin(content) for name, content in files.items()}, "source_supplier": api["direct_supplier"], "selected_certificate_provenance": provenance["selected_certificate"], "execution": {"python_data_review": True, "author_code_executed": False, "native_runs": 0, "provider_original_reads": 0, "ref_mutations": 0, "accepted_old_recompiles": 0}, "native_acceptance": False, "correction_required": False}
    report["executed_program"] = pin(pathlib.Path(__file__).read_bytes())
    report["delegation"] = {"parent": "/root", "assignment": "Independent source/API/mathematics review of Direct's new paired U first-non9 bridge; event9551", "author": "/root/direct196_frontier", "native_owner": "/root"}
    report["reviewer_harness_corrections"] = [
        {"kind": "parser_only", "correction": "Find the theorem/example := by delimiter rather than a preceding local-let := inside the expanded type.", "source_changed": False},
        {"kind": "parser_only", "correction": "Compare the accepted certificate after alpha-renaming its chosen witness and its inner universally quantified index, avoiding a comparison-only name collision.", "source_changed": False}
    ]
    pathlib.Path(args.output).write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "checks": report["checks"], "findings": len(findings), "report": pin(pathlib.Path(args.output).read_bytes())}, ensure_ascii=False))


if __name__ == "__main__":
    main()
