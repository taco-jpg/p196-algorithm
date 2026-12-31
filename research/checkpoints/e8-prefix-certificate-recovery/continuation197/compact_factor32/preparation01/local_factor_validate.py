#!/usr/bin/env python3
"""Independent data readback and positive-model decoder. No child processes."""
import argparse
import collections
import hashlib
import json
import re
import sys
from pathlib import Path

SOURCES = json.loads(r'''{"originalEncoder":{"git_blob":"142f72f5136450cf9b83c9b158374949b106e5fa","bytes":3928,"sha256":"77f6ee9917887d0b68711f5cea2e77354350b68ebe2dbbc466a4ba9e32879bfe"},"originalMap":{"git_blob":"3ee40d62abf8e3d1b5e01994ea5ea78869a9e0a8","bytes":2659,"sha256":"6bc40f61db41ec159217fa1cb78380d3ae7cafc590039c7601badeffd8fce263"},"donorPorts":{"git_blob":"f11a3e71e70cce35020e5bf55aada6f1f578d31a","bytes":642,"sha256":"e13558b33243d7a64eed2a4f145e4d471aceb2d70da85d3598e3626e1450d6b4"},"transfer112":{"git_blob":"7fedbfc765179d34d5cfc79f588f02b4148b89b3","bytes":20941,"sha256":"7f18eba3f70d5c8db97215e96b71fdaa58ded36610990ed71702cd05befb2ed2"},"groups113":{"git_blob":"bb53672c1b07626091f6b36a367bc625e2d9e890","bytes":18164,"sha256":"4d2e9b8294504c09f9b7e24ab3174aa6d5a115f050ad05250cf243ac4fb399af"},"recurrence115":{"git_blob":"86be1eab703c065825400a4e743263fec69409c1","bytes":9344,"sha256":"d7f96b1cfff967d9c3dff5680c43349aec1e77f2e8694c518f84856d529d1d3c"},"finiteCycle":{"git_blob":"6d0bc0b84341673c4cecc8a0c10949d0c720fc88","bytes":7751,"sha256":"e1c053381286c89e948fae204cebb89cd584671f914c69366bcdfa002d3dcb8b"},"terminalPorts":{"git_blob":"b8d72ecad630187dce7d0ad5412ad4e48847555d","bytes":6612,"sha256":"42baf14084585bf8af9764339f02afee19a8d6e80c6a3804db1f188674de1abb"},"terminalInner":{"git_blob":"1d8613b45d594a9cb5b038012754b1d46a15867c","bytes":8854,"sha256":"6b9150b7df647353f953db1e8b6d74d603c3f57228d41e7e6847756bfcbc3984"},"compactCheck":{"git_blob":"19dcdb4fb9271027e10d1f5d404f9959a9a091ca","bytes":3095,"sha256":"02803638ee53a5968507190a67f1aee12b700a776ace4a30fb04173c18db1c04"},"originalStep":{"git_blob":"d2c888cec5a9411b836893703f92c9a27cf2b0f2","bytes":4820,"sha256":"ece11bd7ad2b56e7d148554a22bb16d006280de7c55a4e7231d06c7b759964f4"},"originalPort":{"git_blob":"8f3609eb62cc4fafe97bfe652914bc92d337d4fd","bytes":3565,"sha256":"33c236ea7c75c95deb8aed399ca1999705a7c11aa21a404d74d8f650652ff976"}}''')
DONOR_PORTS = [[1,1,8],[1,1,0],[0,0,6],[1,1,0],[0,0,0],[0,0,0],[0,1,5],[1,1,0],[0,0,1],[0,0,0],[0,1,0],[1,0,0],[0,0,3],[1,0,0],[0,1,1],[0,0,0],[1,1,8],[1,1,0],[0,0,5],[0,0,0],[1,1,3],[0,0,0],[1,1,7],[1,1,0],[1,1,5],[0,0,0],[1,1,6],[0,1,0],[1,0,0],[0,1,0],[1,1,2],[1,0,0],[0,1,8],[1,1,0],[0,0,5],[1,0,0],[0,1,3],[1,1,0],[0,0,4],[1,1,0],[0,0,2],[0,0,0],[0,0,7],[0,1,0],[1,0,4],[1,0,0],[0,1,4],[1,1,0],[0,0,7],[0,1,0],[1,0,5],[1,0,0],[0,1,3],[0,1,0],[1,0,1],[0,0,0],[0,1,4],[0,0,0],[1,1,8],[0,1,0],[1,1,2],[1,0,0],[0,1,2],[0,0,0],[1,1,6],[0,0,0],[1,1,9],[1,1,0],[1,0,4],[0,1,0],[1,0,7],[1,1,0],[1,0,8],[1,1,0],[1,0,5],[0,1,0],[1,0,2],[1,0,0],[0,0,1],[0,0,0]]
TERMINAL_ROWS = [[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]]
ORDERING = {
    "profiles": "exterior-to-interior; final profile is terminal",
    "columns": "exterior-to-interior; same next-time column entry",
    "choices": "M2+2*O3+4*M0+8*O1; groups start 2,6,...,238",
    "terminalBits": "all240 retained; odd bits are physically unused",
}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def integer(x):
    return type(x) is int

def pin_bytes(raw):
    if isinstance(raw, str):
        raw = raw.encode("utf-8")
    return {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def read_json(path):
    raw = Path(path).read_bytes()
    return json.loads(raw.decode("utf-8")), pin_bytes(raw)

def valid_pin(p):
    return isinstance(p, dict) and set(p) == {"git_blob", "bytes", "sha256"} and \
        isinstance(p["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", p["git_blob"]) is not None and \
        integer(p["bytes"]) and p["bytes"] >= 0 and isinstance(p["sha256"], str) and \
        re.fullmatch(r"[0-9a-f]{64}", p["sha256"]) is not None

def same_pin(actual, expected, name):
    require(valid_pin(expected) and actual == expected, "Exact file pin mismatch: " + name)

def write_json_new(path, value):
    raw = (json.dumps(value, ensure_ascii=True, indent=2) + "\n").encode("utf-8")
    with open(path, "xb") as handle:
        handle.write(raw)
    return pin_bytes(raw)

def terminal_port(t, e):
    return ([e,0,4+e], [0,0,0], [e,1,6-e], [0,1,0], [e,0,5+e], [1,1,0],
            [e,0,8-e], [1,1,0], [e,0,2+e], [1,0,0], [e,1,2-e], [0,0,0])[t % 12]

def validate_config(c):
    require(isinstance(c, dict) and set(c) == {
        "schema", "attempt_id", "depth", "u", "period", "terminal_family", "scope_receipt"
    }, "Configuration fields")
    require(c["schema"] == "p196.local-factor.config.v1" and c["u"] == 0 and c["period"] == 240,
            "Configuration identity")
    require(integer(c["depth"]) and 1 <= c["depth"] <= 256, "Depth domain")
    require(c["terminal_family"] == SOURCES["terminalPorts"]["git_blob"], "Terminal supplier")
    require(isinstance(c["attempt_id"], str) and
            re.fullmatch(r"[a-z0-9][a-z0-9-]{5,127}", c["attempt_id"]) is not None, "Attempt identifier")
    require(c["scope_receipt"] is None or valid_pin(c["scope_receipt"]), "Scope receipt pin")

def validate_contract(args, config, config_pin):
    c, cp = read_json(args.contract)
    require(c.get("schema") == "p196.local-factor.contract.v1", "Input contract schema")
    require(c.get("status") == "QUALIFIED_INPUT_SOURCE", "Input source remains held")
    same_pin(config_pin, c.get("configuration"), "configuration")
    require(c.get("suppliers") == SOURCES, "Exact accepted supplier closure")
    scope = c.get("scope")
    require(scope == {
        "depth": config["depth"], "u": 0, "period": 240,
        "initial_width": 2*config["depth"]+2,
        "width_schedule": [2*config["depth"]+2,2*config["depth"]+1,2*config["depth"]+1,2*config["depth"]+2],
        "all_mass_classes": True, "head_filter": None, "lap_distinctness_filter": None,
        "terminal_family": SOURCES["terminalPorts"], "all_240_terminal_bits_retained": True,
        "all_60_fin16_codes_per_layer": True, "canonical_pruning": False
    }, "Exact selected scope")
    binding = c.get("binding", {})
    require(isinstance(binding.get("parent_commit"), str) and
            re.fullmatch(r"[0-9a-f]{40}", binding["parent_commit"]) is not None, "Fresh parent binding")
    for key in ("scope_receipt", "source_peer", "input_control"):
        require(valid_pin(binding.get(key)), "Held binding: " + key)
    same_pin(binding["scope_receipt"], config["scope_receipt"], "selected scope receipt")
    source_paths = {
        "encoder": args.encoder_source,
        "validator": __file__,
        "renderer": args.renderer_source,
        "mapChecker": args.map_checker_source,
    }
    for key, filename in source_paths.items():
        same_pin(pin_bytes(Path(filename).read_bytes()), c.get("sources", {}).get(key), key)
    require(c.get("execution_ownership") == "ROOT_ONLY_NO_PROCESS_AUTHORITY_IN_THIS_CONTRACT",
            "Execution ownership")
    return c, cp

def parse_dimacs(path):
    raw = Path(path).read_bytes()
    require(b"\r" not in raw and raw.endswith(b"\n"), "Canonical DIMACS line endings")
    lines = raw.decode("ascii").splitlines()
    require(bool(lines), "Empty DIMACS")
    header = re.fullmatch(r"p cnf ([1-9][0-9]*) ([0-9]+)", lines[0])
    require(header is not None, "DIMACS header")
    variables, expected = map(int, header.groups())
    clauses = []
    histogram = collections.Counter()
    literals = 0
    for line in lines[1:]:
        tokens = line.split(" ")
        require(bool(tokens) and tokens[-1] == "0", "DIMACS clause terminator")
        body = tokens[:-1]
        require(all(re.fullmatch(r"-?[1-9][0-9]*", item) for item in body), "DIMACS integer syntax")
        clause = tuple(map(int, body))
        require(all(abs(x) <= variables for x in clause), "DIMACS variable range")
        require(line == (" ".join(map(str, clause)) + " " if clause else "") + "0", "DIMACS canonical clause")
        clauses.append(clause)
        histogram[str(len(clause))] += 1
        literals += len(clause)
    require(len(clauses) == expected, "DIMACS clause count")
    return clauses, {"variables": variables, "clauses": expected, "literals": literals,
                     "histogram": dict(histogram)}, pin_bytes(raw)

class CircuitReadback:
    """Consumes the emitted gate ledger; never allocates a fresh encoder node."""
    def __init__(self, clauses, encoding):
        require(bool(clauses) and clauses[0] == (1,), "Literal one anchor")
        self.clauses, self.encoding = clauses, encoding
        self.ci, self.ni, self.allocated = 1, 0, 1
        self.memo = {}
        self.nodes = encoding["nodes"]
        require(isinstance(self.nodes, list), "Node ledger")
        self.primary_last = None

    def literal(self, v):
        require(integer(v) and 1 <= abs(v) <= self.encoding["counts"]["variables"], "Signed wire range")
        return v

    def fresh_primary(self, v):
        self.allocated += 1
        require(integer(v) and v == self.allocated, "Primary variable identity")
        return v

    def emit(self, xs):
        ys = list(dict.fromkeys(xs))
        if 1 in ys or any(-x in ys for x in ys):
            return
        normalized = tuple(x for x in ys if x != -1)
        require(self.ci < len(self.clauses) and self.clauses[self.ci] == normalized,
                "Clause ledger mismatch at " + str(self.ci))
        self.ci += 1

    def node(self, op, a, b):
        if a > b:
            a, b = b, a
        key = (op, a, b)
        if key in self.memo:
            return self.memo[key]
        require(self.primary_last is not None and self.ni < len(self.nodes), "Missing gate node")
        z = self.primary_last + self.ni + 1
        require(self.nodes[self.ni] == {"z": z, "op": op, "a": a, "b": b}, "Gate ledger identity")
        require(abs(a) < z and abs(b) < z, "Topological gate inputs")
        self.ni += 1
        self.memo[key] = z
        if op == "and":
            for clause in ((-z,a),(-z,b),(z,-a,-b)):
                self.emit(clause)
        else:
            require(op == "xor", "Gate opcode")
            for clause in ((-a,-b,-z),(a,b,-z),(a,-b,z),(-a,b,z)):
                self.emit(clause)
        return z

    def land(self, a, b):
        if a == -1 or b == -1 or a == -b: return -1
        if a == 1: return b
        if b == 1 or a == b: return a
        return self.node("and", a, b)

    def lor(self, a, b):
        return -self.land(-a, -b)

    def lxor(self, a, b):
        if a == -1: return b
        if b == -1: return a
        if a == 1: return -b
        if b == 1: return -a
        if a == b: return -1
        if a == -b: return 1
        return self.node("xor", a, b)

    def eq(self, a, b):
        self.emit((-a,b))
        self.emit((a,-b))

    def eq_word(self, a, b):
        require(len(a) == len(b), "Equal word widths")
        for x, y in zip(a, b): self.eq(x, y)

    def norm(self, q, carry):
        z = []
        for v in q:
            z.append(self.lxor(v, carry))
            carry = self.land(v, carry)
        cout = self.lor(z[4], self.land(z[3], self.lor(z[2], z[1])))
        return ([z[0], self.lxor(z[1],cout), self.lxor(z[2],self.land(cout,-z[1])),
                 self.lxor(z[3],self.land(cout,self.lor(z[1],z[2])))], cout)

    def add_digits(self, a, b):
        if a == b: return [-1] + list(a)
        carry, q = -1, []
        for i in range(4):
            x = self.lxor(a[i], b[i])
            q.append(self.lxor(x, carry))
            carry = self.lor(self.land(a[i],b[i]), self.land(x,carry))
        return q + [carry]

    def position(self):
        return {"clauses": self.ci, "nodes": self.ni,
                "variables": (self.primary_last if self.primary_last is not None else self.allocated) + self.ni}

def constant_bits(x, width):
    return [1 if (x >> i) & 1 else -1 for i in range(width)]

def select_bit(e, a, b):
    return (1 if a else -1) if a == b else (e if a == 0 else -e)

def structural_readback(clauses, e, config):
    r = config["depth"]
    require(e.get("schema") == "p196.local-factor.encoding.v1" and e.get("config") == config,
            "Encoding configuration join")
    require(e.get("sourcePins") == SOURCES and e.get("ordering") == ORDERING, "Encoding source/order join")
    require(e.get("selectedFilters") == [] and e.get("terminalRows") == TERMINAL_ROWS and
            e.get("donorPorts") == DONOR_PORTS, "Literal source scope")
    require(e.get("dimensions") == {"depth": r, "period": 240, "groups": 60, "choicesPerGroup": 16,
            "initialWidth": 2*r+2, "widthSchedule": [2*r+2,2*r+1,2*r+1,2*r+2]}, "Encoding dimensions")
    bits, profiles, columns, choices = e["terminalBits"], e["profiles"], e["columns"], e["choices"]
    require(isinstance(bits,list) and len(bits)==240, "All240 terminal bits")
    require(isinstance(profiles,list) and len(profiles)==r+1 and
            all(isinstance(p,list) and len(p)==240 for p in profiles), "All full profiles")
    require(isinstance(columns,list) and len(columns)==r and
            all(isinstance(x,list) and len(x)==240 for x in columns), "All full columns")
    require(isinstance(choices,list) and len(choices)==r and
            all(isinstance(x,list) and len(x)==60 for x in choices), "All group codes")
    c = CircuitReadback(clauses,e)
    for v in bits: c.fresh_primary(v)
    for t in range(240):
        lo,hi,d = DONOR_PORTS[t%80]
        require(profiles[0][t] == {"lo": 1 if lo else -1, "hi": 1 if hi else -1,
                "delay": constant_bits(d,4)}, "Full donor boundary")
    for j in range(1,r):
        for t in range(240):
            p = profiles[j][t]
            require(isinstance(p,dict) and set(p)=={"lo","hi","delay"}, "Port field identity")
            c.fresh_primary(p["lo"]); c.fresh_primary(p["hi"])
            d = p["delay"]
            require(isinstance(d,list) and len(d)==4, "Delay bit width")
            if t%2==0:
                for v in d: c.fresh_primary(v)
                c.emit((-d[3],-d[2])); c.emit((-d[3],-d[1]))
            else:
                require(d==[-1]*4, "Odd delay is exactly zero")
    for t in range(240):
        a,b = terminal_port(t,0),terminal_port(t,1)
        require(profiles[r][t] == {
            "lo": select_bit(bits[t],a[0],b[0]), "hi": select_bit(bits[t],a[1],b[1]),
            "delay": [select_bit(bits[t],(a[2]>>k)&1,(b[2]>>k)&1) for k in range(4)]
        }, "Full terminal family")
    for row in columns:
        for q in row:
            require(isinstance(q,list) and len(q)==5, "Coefficient bit width")
            for v in q: c.fresh_primary(v)
            c.emit((-q[4],-q[3])); c.emit((-q[4],-q[2])); c.emit((-q[4],-q[1],-q[0]))
    c.primary_last = c.allocated
    require(e["primaryLast"] == c.primary_last and e["domainEnd"] == c.position(), "Primary/domain endpoint")
    require(isinstance(e["cells"],list) and len(e["cells"])==240*r, "All original Step cells")
    for j in range(r):
        for t in range(240):
            before = c.position()
            p,q,x,y = profiles[j][t],profiles[j+1][t],columns[j][t],columns[j][(t+1)%240]
            ld,lc = c.norm(x,p["lo"])
            hd,hc = c.norm(x,q["hi"])
            c.eq(lc,q["lo"]); c.eq(hc,p["hi"])
            if t%4==0:
                c.eq_word(p["delay"],ld); c.eq_word(y,c.add_digits(hd,q["delay"]))
            elif t%2==0:
                c.eq_word(q["delay"],hd); c.eq_word(y,c.add_digits(ld,p["delay"]))
            else:
                c.eq_word(y,c.add_digits(ld,hd))
            require(e["cells"][240*j+t] == {"layer":j,"t":t,"before":before,"after":c.position()},
                    "Original Step cell boundaries")
    for j in range(r):
        for b in range(60):
            t2,t3,t0,t1 = ((4*b+2+s)%240 for s in range(4))
            code = [profiles[j][t2]["lo"],c.lxor(profiles[j][t3]["hi"],profiles[j+1][t3]["lo"]),
                    profiles[j][t0]["lo"],c.lxor(profiles[j][t1]["hi"],profiles[j+1][t1]["lo"])]
            require(choices[j][b] == code, "Exact M2/O3/M0/O1 signed joins")
    require(c.ci==len(clauses) and c.ni==len(e["nodes"]), "Complete clause/node ledger")
    require(e["counts"]["variables"]==c.primary_last+c.ni, "All variable identities")
    return {"primary_variables":c.primary_last-1,"constant_variables":1,"gate_nodes":c.ni,
            "original_step_cells":240*r,"group_codes":60*r,"terminal_bits":240,
            "physically_used_terminal_bits":120,"all_clauses_checked":c.ci}

def load_inputs(args):
    config, config_pin = read_json(args.config)
    validate_config(config)
    contract, contract_pin = validate_contract(args,config,config_pin)
    e, encoding_pin = read_json(args.encoding)
    clauses, counts, cnf_pin = parse_dimacs(args.cnf)
    require(e.get("counts")==counts, "Whole DIMACS metadata/count equality")
    same_pin(cnf_pin,e.get("cnf"),"DIMACS")
    same_pin(config_pin,e.get("configurationFile"),"encoding configuration")
    same_pin(e.get("encoderSource"),contract["sources"]["encoder"],"encoding source")
    checks = structural_readback(clauses,e,config)
    return {"config":config,"contract":contract,"contract_pin":contract_pin,"encoding":e,
            "clauses":clauses,"counts":counts,"pins":{"cnf":cnf_pin,"encoding":encoding_pin,"config":config_pin},
            "checks":checks}

def readback_report(data):
    return {"schema":"p196.local-factor.readback.v1","status":"EXACT_ORIGINAL_STEP_FULL_PROFILE_CNF",
            "attempt_id":data["config"]["attempt_id"],"contract":data["contract_pin"],
            "files":data["pins"],"counts":data["counts"],"checks":data["checks"],
            "contains_empty_clause":data["counts"]["histogram"].get("0",0)>0,
            "encoder_calls_in_readback":0,"solver_calls":0,"native_calls":0,
            "sourcePins":SOURCES,"sourceFiles":data["contract"]["sources"]}

def parse_total_model(path, variables):
    raw = Path(path).read_bytes()
    values = {}
    statuses = []
    for line in raw.decode("ascii").splitlines():
        line=line.strip()
        if not line or line=="c" or line.startswith("c "): continue
        if line.startswith("s "):
            statuses.append(line)
            continue
        require(line.startswith("v "), "Unexpected original model line")
        for token in line[2:].split():
            require(re.fullmatch(r"-?(0|[1-9][0-9]*)",token) is not None,"Model integer syntax")
            x=int(token)
            if x==0: continue
            require(1<=abs(x)<=variables,"Model variable range")
            v=x>0
            require(abs(x) not in values or values[abs(x)]==v,"Contradictory model assignment")
            values[abs(x)]=v
    require(statuses==["s SATISFIABLE"],"Exactly one SAT status required")
    require(len(values)==variables and all(i in values for i in range(1,variables+1)),"Total model required")
    return values,pin_bytes(raw)

def literal_value(model, x):
    return model[abs(x)] if x>0 else not model[abs(x)]

def word_value(model, xs):
    return sum((1<<i) for i,x in enumerate(xs) if literal_value(model,x))

def valid_port(t,p):
    return len(p)==3 and all(integer(v) for v in p) and p[0] in (0,1) and p[1] in (0,1) and \
        0<=p[2]<=9 and (t%2==0 or p[2]==0)

def original_step(t,p,x,y,q):
    if not (valid_port(t,p) and 0<=x<=18 and 0<=y<=18): return False
    if (x+p[0])//10!=q[0] or (x+q[1])//10!=p[1]: return False
    left,right=(x+p[0])%10,(x+q[1])%10
    if t%4==0:
        return left==p[2] and right+q[2]==y
    if t%2==0:
        return left+p[2]==y and q[2]==right
    return left+right==y and q[2]==0

def nat_sub(a,b):
    return max(0,a-b)

def residue_value(lo,hi,r):
    return 9 if (hi==0 and r==9) or (hi==1 and r==0) else nat_sub(10*lo+r,hi)

def growing(q):
    return residue_value(q[0],q[1],q[2])

def odd_value(q,y,e):
    return 9 if e==1 else nat_sub(y+20*q[0],q[1])//2

def moving(q,y):
    return residue_value(q[0],q[1],nat_sub(y,q[2]))

def predecessor_at(q,odd,t):
    a,b,c,d=t%240,(t+1)%240,(t+2)%240,(t+3)%240
    if a%4==2: return growing(q[a])
    if a%4==1: return odd_value(q[a],growing(q[b]),odd(a))
    if a%4==0: return moving(q[a],odd_value(q[b],growing(q[c]),odd(b)))
    return odd_value(q[a],moving(q[b],odd_value(q[c],growing(q[d]),odd(c))),odd(a))

def predecessor_low(q,odd,low,t):
    return low(t) if t%2==0 else (predecessor_at(q,odd,(t+1)%240)+q[t][1])%2

def predecessor_profile_at(q,odd,low,t):
    x,y=predecessor_at(q,odd,t),predecessor_at(q,odd,(t+1)%240)
    l=predecessor_low(q,odd,low,t)
    delay=(x+l)%10 if t%4==0 else (nat_sub(y,(x+l)%10) if t%2==0 else 0)
    return [l,(x+q[t][1])//10,delay]

def arithmetic_at(q,odd,low,t):
    x,y=predecessor_at(q,odd,t),predecessor_at(q,odd,(t+1)%240)
    l=predecessor_low(q,odd,low,t)
    lo,hi,d=q[t]
    if not (x<=18 and (x+l)//10==lo): return False
    if t%4==0: return d<=y<=d+9
    if t%2==0: return d<=9 and (x+l)%10<=y<=(x+l)%10+9
    if d!=0: return False
    if odd(t)==1: return y==9 and lo!=hi
    return hi<=y+20*lo and (x+hi)//10==lo

def chosen_odd(codes,t):
    code=codes[((t+238)%240)//4]
    return (code>>(1 if t%4==3 else 3))&1

def chosen_low(codes,t):
    code=codes[((t+238)%240)//4]
    return (code>>(0 if t%4==2 else 2))&1

def scalar_step(t,p,row):
    digits=[]
    carry=p[0]
    for x in row:
        value=x+carry
        digits.append(value%10)
        carry=value//10
    carry_ok=carry==p[1]
    delay_ok=t%4!=0 or bool(digits) and digits[0]==p[2]
    if t%4==0: digits=digits[1:]
    elif t%2==0: digits=digits+[p[2]]
    nxt=[digits[i]+digits[-1-i] for i in range(len(digits))]
    return nxt,carry_ok,delay_ok

def validate_numeric_candidate(config, terminal_bits, profiles, columns, codes):
    r=config["depth"]
    require(len(terminal_bits)==240 and all(x in (0,1) and integer(x) for x in terminal_bits),"Decoded E")
    require(len(profiles)==r+1 and all(len(row)==240 for row in profiles),"Decoded profiles")
    require(len(columns)==r and all(len(row)==240 for row in columns),"Decoded columns")
    require(len(codes)==r and all(len(row)==60 for row in codes),"Decoded choices")
    for j,row in enumerate(profiles):
        for t,p in enumerate(row): require(valid_port(t,p),"Full Valid profile "+str((j,t)))
    for t in range(240):
        require(profiles[0][t]==DONOR_PORTS[t%80],"Actual original donor equality")
        require(profiles[r][t]==terminal_port(t,terminal_bits[t]),"Full terminal family equality")
    for j,row in enumerate(columns):
        require(all(integer(x) and 0<=x<=18 for x in row),"Column coefficient range")
        require(all(integer(c) and 0<=c<16 for c in codes[j]),"All Fin16 domains")
        p,q=profiles[j],profiles[j+1]
        for t in range(240):
            require(original_step(t,p[t],row[t],row[(t+1)%240],q[t]),"Original Step "+str((j,t)))
        for b,code in enumerate(codes[j]):
            t2,t3,t0,t1=((4*b+2+s)%240 for s in range(4))
            observed=p[t2][0]+2*int(p[t3][1]!=q[t3][0])+4*p[t0][0]+8*int(p[t1][1]!=q[t1][0])
            require(code==observed,"Observed complete group code")
            odd=lambda t,c=code:(c>>(1 if t%4==3 else 3))&1
            low=lambda t,c=code:(c>>(0 if t%4==2 else 2))&1
            for t in (t2,t3,t0,t1):
                require(arithmetic_at(q,odd,low,t),"Original GroupCompatible "+str((j,b,t)))
                require(predecessor_profile_at(q,odd,low,t)==p[t],"SAME GroupMatches profile")
                require(predecessor_at(q,odd,t)==row[t],"SAME grouped column")
    # Evaluate the accepted exterior-to-interior recurrence from its terminal tail.
    current=[terminal_port(t,terminal_bits[t]) for t in range(240)]
    computed_columns=[]
    for j in range(r-1,-1,-1):
        require(current==profiles[j+1],"Computed target identity")
        odd=lambda t,ks=codes[j]:chosen_odd(ks,t)
        low=lambda t,ks=codes[j]:chosen_low(ks,t)
        x=[predecessor_at(current,odd,t) for t in range(240)]
        p=[predecessor_profile_at(current,odd,low,t) for t in range(240)]
        require(x==columns[j] and p==profiles[j],"Accepted115 recurrence identity")
        require(all(arithmetic_at(current,odd,low,t) for t in range(240)),"ArithmeticChain")
        computed_columns.insert(0,x)
        current=p
    require(current==[DONOR_PORTS[t%80] for t in range(240)] and computed_columns==columns,
            "Full donor certificate boundary")
    rows=[]
    for t in range(240):
        left=[columns[j][t] for j in range(r)]
        row=left+TERMINAL_ROWS[t%12]+list(reversed(left))
        require(row==list(reversed(row)) and len(row)==2*r+len(TERMINAL_ROWS[t%12]),"Assembled geometry")
        require(all(0<=x<=18 for x in row),"Assembled domain")
        rows.append(row)
    flags=[]
    for t in range(240):
        nxt,carry_ok,delay_ok=scalar_step(t,DONOR_PORTS[t%80],rows[t])
        require(carry_ok and delay_ok and nxt==rows[(t+1)%240],"Actual scalar trace "+str(t))
        flags.append({"t":t,"carry":carry_ok,"delay":delay_ok,"ok":True})
    rows.append(rows[0][:])
    require(rows[240]==rows[0],"Original C240=C0")
    return rows,flags

def decode(args,data):
    supplied_receipt,receipt_pin=read_json(args.receipt)
    require(supplied_receipt==readback_report(data),"Exact independent input receipt")
    positive,positive_pin=read_json(args.positive_return)
    require(positive.get("schema")=="p196.local-factor.positive-return.v1" and
            positive.get("solver_calls")==1 and positive.get("returncode")==10 and
            positive.get("status")=="SAT","Original one-call SAT terminal required")
    require(positive.get("attempt_id")==args.solver_attempt,"Fresh solver attempt")
    require(isinstance(args.solver_attempt,str) and
            re.fullmatch(r"[a-z0-9][a-z0-9-]{5,127}",args.solver_attempt) is not None,"Solver attempt syntax")
    same_pin(receipt_pin,positive.get("input_receipt"),"solver input receipt")
    same_pin(data["pins"]["cnf"],positive.get("cnf"),"solver exact CNF")
    require(valid_pin(positive.get("solver_terminal")) and valid_pin(positive.get("authorization")) and
            valid_pin(positive.get("solver_binary")),"Original terminal/authority/binary pins")
    model,model_pin=parse_total_model(args.model,data["counts"]["variables"])
    same_pin(model_pin,positive.get("model"),"original model stream")
    for i,clause in enumerate(data["clauses"]):
        require(any(literal_value(model,x) for x in clause),"Unsatisfied original clause "+str(i))
    e=data["encoding"]
    for node in e["nodes"]:
        a,b=literal_value(model,node["a"]),literal_value(model,node["b"])
        expected=(a and b) if node["op"]=="and" else a!=b
        require(model[node["z"]]==expected,"Model gate semantics")
    bits=[int(literal_value(model,x)) for x in e["terminalBits"]]
    profiles=[[[int(literal_value(model,p["lo"])),int(literal_value(model,p["hi"])),
                word_value(model,p["delay"])] for p in row] for row in e["profiles"]]
    columns=[[word_value(model,x) for x in row] for row in e["columns"]]
    codes=[[word_value(model,x) for x in row] for row in e["choices"]]
    rows,flags=validate_numeric_candidate(data["config"],bits,profiles,columns,codes)
    candidate={
        "schema":"p196.local-factor.candidate.v1",
        "status":"VERIFIED_TOTAL_MODEL_LINKS_AND_SCALAR_TRACE_AWAITING_ORIGINAL_MAP_READBACK",
        "config":data["config"],"solver_attempt":args.solver_attempt,"sourcePins":SOURCES,
        "input_files":data["pins"],"input_receipt":receipt_pin,"contract":data["contract_pin"],
        "positive_return":positive_pin,"model":model_pin,"counts":data["counts"],
        "terminal_bits":bits,"profiles_exterior_to_interior":profiles,
        "columns_exterior_to_interior":columns,"choices_exterior_to_interior":codes,
        "all241_rows":rows,"all240_flags":flags,
        "checkpoints":[{"t":t,"row":rows[t]} for t in (0,80,160,240)],
        "lean_status":"NOT_RENDERED_NOT_ENTERED"
    }
    output=Path(args.out)
    require(not output.exists(),"Fresh positive output directory required")
    output.mkdir()
    candidate_pin=write_json_new(output/"CANDIDATE.json",candidate)
    report={
        "schema":"p196.local-factor.model-validation.v1","status":"TOTAL_MODEL_EVERY_CLAUSE_FULL_LINKS_SCALAR_TRACE_PASS",
        "candidate":candidate_pin,"contract":data["contract_pin"],"input_receipt":receipt_pin,
        "positive_return":positive_pin,"model":model_pin,"files":data["pins"],
        "variables":data["counts"]["variables"],"clauses_checked":len(data["clauses"]),
        "nodes_checked":len(e["nodes"]),"original_steps_checked":240*data["config"]["depth"],
        "group_codes_checked":60*data["config"]["depth"],"scalar_steps_checked":240,
        "checkpoint_times":[0,80,160,240],"sourceFiles":data["contract"]["sources"],
        "original_javascript_map_calls":0,"solver_calls_in_decoder":0,"native_calls":0
    }
    report_pin=write_json_new(output/"MODEL_VALIDATION.json",report)
    return {"status":report["status"],"candidate":candidate_pin,"validation":report_pin,
            "original_map_readback_pending":True,"native_pending":True}

def main(argv=None):
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=("readback","decode"))
    for name in ("cnf","encoding","config","contract","encoder-source","renderer-source","map-checker-source","out"):
        parser.add_argument("--"+name,required=True)
    for name in ("receipt","positive-return","model","solver-attempt"):
        parser.add_argument("--"+name)
    args=parser.parse_args(argv)
    data=load_inputs(args)
    if args.mode=="readback":
        report=readback_report(data)
        output_pin=write_json_new(args.out,report)
        result={"status":report["status"],"readback":output_pin,"counts":data["counts"]}
    else:
        require(all(getattr(args,k) for k in ("receipt","positive_return","model","solver_attempt")),
                "Complete original positive-return inputs required")
        result=decode(args,data)
    print(json.dumps(result,sort_keys=True))

if __name__=="__main__":
    try:
        main()
    except Exception as error:
        print("REJECTED: "+str(error),file=sys.stderr)
        sys.exit(1)
