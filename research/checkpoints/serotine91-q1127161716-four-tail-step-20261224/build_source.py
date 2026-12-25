import hashlib,json,re
from pathlib import Path

ROOT=Path(__file__).resolve().parent
MODULE="P196.Direct196Nongrowth.Q1127161716FourTailStep"
ENDPOINT=MODULE+".growth_two_nongrowths_four_tail_step"
SOURCE_FILE="Q1127161716FourTailStep.lean.txt"
source_path=ROOT/SOURCE_FILE
raw=source_path.read_bytes()
assert raw.rstrip(b"\n")+b"\n" == raw or raw.endswith(b"\n\n")
raw=raw.rstrip(b"\n")+b"\n"
assert len(raw)==9517 and hashlib.sha256(raw).hexdigest()=="d5da56f3bb63bac5219a121a9c29d48c0e04f89dfee049711f0e7adda5548077"
source_path.write_bytes(raw)
source=raw.decode()
pin=lambda s:{"bytes":len(s.encode()),"sha256":hashlib.sha256(s.encode()).hexdigest()}
js=lambda v:json.dumps(v,ensure_ascii=False,indent=2)+"\n"
marker="theorem growth_two_nongrowths_four_tail_step"
start=source.index(marker)
signature=source[start:source.index(" := by",start)]
args="q L i hq hi0 hi hg hs0 ht0 hprev hqLow hqBackPrev hsLow hsBack htLow htBack hsmall"
example="example"+signature[len(marker):]+" := by\n  exact "+ENDPOINT+" "+args+"\n"
header="import "+MODULE+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"
audit=header+example+"\n#print axioms "+ENDPOINT+"\n"
scope="One generic SAME-row endpoint at arbitrary 1<=i<L after coefficient4, with one growth followed by two nongrowths. All six given low/reflected cuts are actual carries of q or its successors; the only smallness assumption is the third successor at i. Derive q_i in{5,6,7,9,14,15,16}, first-successor_i in{9,10,11,14}, next first-successor low carry1, 和 four correlated coefficient/reflected-cut profiles. No orbit age, earlier fixed prefix, palindrome, final nongrowth, or free-bit public premise is added."
meta={"schema":"p196-r91-generic-q16-four-tail-step-endpoints-v1","status":"SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW","module":MODULE,"endpoints":[ENDPOINT],"audit_layout":"batched","audit_header":header,"type_examples":[example],"source":{"path":SOURCE_FILE,**pin(source)},"audit":{"path":"ImportedAudit.lean.txt",**pin(audit)},"imports":["P196.Foundations.LychrelDigitSums"],"scope":scope}
notes="""# Generic SAME-row step after coefficient four

## Exact state

Let M=L+1, s=nextColumns(q,L), t=nextColumns(s,M), r=nextColumns(t,M).
The public hypotheses retain admissible q, 1<=i<L, the actual G/NG/NG
transitions, q(i-1)=4, q.low_i=0, q.back_(i-1)=0,
s.low_i=s.back_i=t.low_i=1, t.back_i=0, 和 r_i<=9.
No present q.back_i value is assumed. Every reflected bit is an actual carry.

Write v=q_i, eta=q.back_(i+1), alpha=q.back_i,
beta=s.back_(i+1), gamma=t.back_(i+1), c=q.low_(i+1),
a=s_i, d=s.low_(i+1), b=t_i, e=t.low_(i+1).
Admissibility supplies v,a<=18 和 eta,beta,gamma<=1.

## Conserved column equations

The three copied Foundation adapters give:

- alpha=(v+eta)/10, c=v/10, a+10c=v+4+alpha.
- 1=(a+beta)/10, d=(a+1)/10,
  b+10(d+1)=2a+1+beta.
- 0=(b+gamma)/10, e=(b+1)/10,
  r_i+10e=2b+1+gamma.

All divisions are natural-number division. The growth uses the original
width L; both later rows use the SAME width M=L+1.

## Two nongrowths restrict the middle coefficient

The actual s reflected cut gives a>=9. Its admissible upper bound18 yields
d=1. The next reflected cut gives b<=9. Consequently b+19=2a+beta.

If b=9, that equality forces a=14 和 beta=0. The last reflected cut forces
gamma=0; then e=1 和 r_i=9.

If b<9, then e=0 和 r_i<=9 force b<=4. The equality then gives
a in{9,10,11}. This proves a in{9,10,11,14} without row enumeration.

## Growth restricts the original coefficient

For v<=8, alpha=c=0 和 a=v+4, leaving v in{5,6,7}.
For v=9, c=0 和 a=13+alpha; the middle cover forces a=14,
alpha=eta=1. For v>=10, v<=18 和 eta<=1 give alpha=c=1,
so a+5=v, leaving v in{14,15,16}.

Therefore v in{5,6,7,9,14,15,16}.

## Correlated profiles retained publicly

| Original coefficient v | First successor a | Reflected correlation | Second successor b | Third successor r_i | Next t low carry |
| --- | --- | --- | --- | --- | --- |
| 5 or14 | 9 | beta=1 | 0 | 1+gamma | 0 |
| 6 or15 | 10 | beta,gamma are the actual bits | 1+beta | 3+2beta+gamma | 0 |
| 7 or16 | 11 | beta+gamma<=1 | 3+beta | 7+2beta+gamma | 0 |
| 9 | 14 | eta=alpha=1; beta=gamma=0 | 9 | 9 | 1 |

The v=9 profile also retains q.low_(i+1)=0. Every case retains
s.low_(i+1)=1. The proof does not assert that any scalar case occurs on
an orbit, 和 it does not exclude any branch beyond the stated cover.

## Verification boundary

The source contains two small private arithmetic lemmas followed by one
public actual-carry theorem. Three private physical adapters are copied
byte-exact from the reviewed NineTailStep source. No native compiler,
proof replay, inverse query, orbit evaluation, or coefficient enumeration
was performed while constructing this package. Independent source/API
review 和 a separately authorized original strict gate remain outstanding.
"""
helpers=source[source.index("private theorem back_equation"):source.index("private theorem two_nongrowths_small_profile")]
expected_helpers={"bytes":1052,"sha256":"e9aa95a2a9c447203df7086657294efb834436b48e8c3aba2b2c0080fe602c49"}
provenance={"schema":"p196-r91-generic-q16-four-tail-step-provenance-v1","status":"SOURCE_ONLY_NOT_NATIVE_ACCEPTANCE","scope":scope,"direct_imports":["P196.Foundations.LychrelDigitSums"],"template":{"module":"P196.Direct196Nongrowth.Q1127161716NineTailStep","source":{"bytes":7673,"sha256":"457d555a34859a1a329b0067ac3184f6d34ee19ebd944fbbc735acbcf58b67c4"},"candidate":"a2357b3201b38b09b6e7d084fb729c8559b600ed","original_intake":{"commit":"8034b68c8f0114061288131bbba70268dcec1417","path":"research/checkpoints/serotine91-original-intakes-20261224/q1127161716-nine-tail-step.json","bytes":32244,"sha256":"8c68bddcce3fdb99a88c762b048498a175c597850cbf82b50b152b15b14c7752","status":"INDEPENDENT_FULL16_PASS_REPORTED_NO_DUPLICATE_INTAKE"},"copied_helpers":["back_equation","growth_equation","nongrowth_equation"],"copied_helper_block":expected_helpers,"template_is_not_a_direct_import":True},"new_private_arithmetic":["two_nongrowths_small_profile","four_tail_scalar"],"public_endpoint":ENDPOINT,"arithmetic_method":"Symbolic division/carry identities and bounded case splits; no row or orbit enumeration.","new_native_executions":0,"old_native_executions":0,"ref_mutations":0,"inverse_queries":0,"orbit_evaluations":0,"source_review":"PENDING","dependency_acceptance":"SOLE_FOUNDATION_ACCEPTED","audit_envelope":"Every example has exactly one terminal LF. Native join and canonical trimEnd/two-LF renderers agree."}
checks=[]
def check(name,ok,detail=None):
    assert ok,name
    checks.append({"name":name,"pass":True,**({"detail":detail} if detail is not None else {})})
check("source frozen exact",pin(source)=={"bytes":9517,"sha256":"d5da56f3bb63bac5219a121a9c29d48c0e04f89dfee049711f0e7adda5548077"})
check("only accepted Foundation import",re.findall(r"^import (.+)$",source,re.M)==["P196.Foundations.LychrelDigitSums"])
check("one public theorem",re.findall(r"^theorem (\w+)",source,re.M)==["growth_two_nongrowths_four_tail_step"])
check("five private lemmas",len(re.findall(r"^private theorem ",source,re.M))==5)
check("three copied physical helpers exact",pin(helpers)==expected_helpers)
check("public example regenerated from exact header",example.startswith("example"+signature[len(marker):]+" := by\n"))
check("exact theorem application",example.endswith("exact "+ENDPOINT+" "+args+"\n"))
check("no public artificial carry variables",all(x not in signature for x in ["(eta","(alpha","(beta","(gamma"]))
check("no assumed current q reflected cut","(hqBack :" not in signature)
check("previous coefficient four","(hprev : q (i-1) = 4)" in signature)
check("actual current q low zero","(hqLow : carry q i = 0)" in signature)
check("actual previous q back zero","(hqBackPrev : carry q (L-(i-1)) = 0)" in signature)
check("actual s low one","(hsLow : carry (nextColumns q L) i = 1)" in signature)
check("actual s back one","(hsBack : carry (nextColumns q L) (L+1-i) = 1)" in signature)
check("actual t low one","(htLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)" in signature)
check("actual t back zero","(htBack : carry (nextColumns (nextColumns q L) (L+1)) (L+1-i) = 0)" in signature)
check("only requested interior room","(hi0 : 1 ≤ i) (hi : i < L)" in signature)
check("no public orbit premise","orbit " not in signature and "Canonical" not in signature)
check("no public palindrome premise","Palindrome" not in signature and "palindrome" not in signature)
check("full seven coefficient cover","q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16" in signature)
check("full four middle coefficient cover","s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14" in signature)
check("all four correlated profiles",all(x in signature for x in ["q i=5 ∨ q i=14 →","q i=6 ∨ q i=15 →","q i=7 ∨ q i=16 →","q i=9 →"]))
check("current q back nine profile retained","carry q (L-i)=1" in signature)
check("actual width grows once","let M := L+1" in source and "have wq : nextWidth q L = M" in source)
check("successor admissibility from original normalization",source.count("NormalizationBridge.admissible_next")==2)
check("all three next reflected bits bounded",all(x in source for x in ["have etaBound :=","have betaBound :=","have gammaBound :="]))
check("native audit renderer exact",header+"\n".join(meta["type_examples"])+"\n"+"\n".join("#print axioms "+x for x in meta["endpoints"])+"\n"==audit)
check("canonical audit renderer exact",header+"\n\n".join(x.rstrip() for x in meta["type_examples"])+"\n\n"+"\n".join("#print axioms "+x for x in meta["endpoints"])+"\n"==audit)
check("one terminal LF in each example",all(x.endswith("\n") and not x.endswith("\n\n") for x in meta["type_examples"]))
check("one fully qualified axiom print in audit",audit.count("#print axioms ")==1 and ("#print axioms "+ENDPOINT) in audit)
check("no proof escape",not re.search(r"\b(sorry|admit|native_decide|unsafe)\b",source))
check("no axiom declaration",not re.search(r"^\s*(private\s+)?axiom\s",source,re.M))
check("no unsupported by_contra tactic","by_contra" not in source)
check("potentially redundant private row bound retained underscored","(_ha : a ≤ 18)" in source)
for name,text in {"ImportedAudit.lean.txt":audit,"ENDPOINTS.json":js(meta),"PROOF_NOTES.md":notes,"PROVENANCE.json":js(provenance),"STATIC_CHECKS.json":js({"status":"AUTHOR_STATIC_CHECKS_PASS_NOT_NATIVE","checks":checks,"count":len(checks),"native_executions":0})}.items():
    (ROOT/name).write_text(text)
files=[SOURCE_FILE,"ImportedAudit.lean.txt","ENDPOINTS.json","PROOF_NOTES.md","PROVENANCE.json","STATIC_CHECKS.json","build_source.py"]
freeze={"schema":"p196-r91-generic-q16-four-tail-step-freeze-v1","status":"SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW","files":{name:{"bytes":len((ROOT/name).read_bytes()),"sha256":hashlib.sha256((ROOT/name).read_bytes()).hexdigest()} for name in files},"public_endpoint_count":1,"static_check_count":len(checks),"native_executions":0,"ref_mutations":0,"remote_requests":0}
(ROOT/"FREEZE.json").write_text(js(freeze))
for name,p in freeze["files"].items():
    b=(ROOT/name).read_bytes();assert len(b)==p["bytes"] and hashlib.sha256(b).hexdigest()==p["sha256"]
print(js(freeze))

