from pathlib import Path
import json,re,hashlib
ROOT=Path(__file__).resolve().parent
def section(source,name,kind="def"):
    start=source.index(kind+" "+name)
    match=re.search(r"^(?:private theorem|private def|theorem|def|end |#print|/--)",source[start+1:],re.M)
    end=start+1+match.start() if match else len(source)
    return source[start:end].rstrip()
old7=(ROOT/"reference/old7147refinement/source.lean").read_text()
oldf=(ROOT/"reference/61415/source.lean").read_text()
d7=section(old7,"SevenFourteenSevenSixteenAt")
df=section(oldf,"FifteenEightSevenFamilyEarlierAt")
marker7="  ∃ (r : Nat → Nat) (R u v w l c : Nat),\n"
markerf="  ∃ (r : Nat → Nat) (R l c : Nat),\n"
assert d7.count(marker7)==1 and df.count(markerf)==1
body7=d7.split(marker7)[1]
bodyf=df.split(markerf)[1]
part7="""/-- The whole accepted same-tuple refinement remains literal.
Only the high third-bit arm is removed; all three surviving fourth/port
cases are retained, including the free final bit in the source-fourth18 case. -/
def SevenFourteenSevenFourthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  SevenFourteenSevenSixteenAt t n d ∧
  carry (columnSum d n) 3=0 ∧ carry (columnSum d n) (n-3)=1 ∧
  (columnSum d n 3=9 ∨ columnSum d n 3=10) ∧
  ∃ (r : Nat → Nat) (R u v w l c : Nat),
    (
"""+body7+"""
    ) ∧ v=0 ∧ (columnSum r R 3=9 ∨ columnSum r R 3=18) ∧
    ((columnSum d n 3=9 ∧ columnSum r R 3=9 ∧ w=0 ∧ l=0 ∧ c=0) ∨
     (columnSum d n 3=9 ∧ columnSum r R 3=18 ∧ w=1 ∧ l=1) ∨
     (columnSum d n 3=10 ∧ columnSum r R 3=9 ∧ w=1 ∧ l=0 ∧ c=1))

"""
partf="""/-- The original new15816 history remains literal on the SAME7147 row.
The current fourth is0,1 or9 and the selected source-bit restriction is appended. -/
def FifteenEightSevenFourthAt
    (t n a j : Nat) (d : Nat → Nat) : Prop :=
  FifteenEightSevenFamilyEarlierAt t n a j d ∧
  (columnSum d n 3=0 ∨ columnSum d n 3=1 ∨ columnSum d n 3=9) ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    (
"""+bodyf+"""
    ) ∧ SevenFourteenSevenFourthAt (t-1) R r

"""
(ROOT/"parts/02_seven_predicate.lean.txt").write_text(part7)
(ROOT/"parts/04_family_predicate.lean.txt").write_text(partf)
p3=ROOT/"parts/03_seven_proof.lean.txt"
s3=p3.read_text().replace("⟨canR,adR,roomR,","⟨_canR,adR,roomR,")
s3=s3.replace("sourceFourth,cases","sourceFourth,caseProfile").replace("vZero,sourceFourth,cases","vZero,sourceFourth,caseProfile")
s3=s3.replace("      simpa only [vOne,wOne,Nat.mul_one,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero]\n        using emission","      have hEmission := emission\n      rw [vOne,wOne] at hEmission\n      simpa only [Nat.add_zero] using hEmission")
p3.write_text(s3)
parts=sorted((ROOT/"parts").glob("*.lean.txt"))
assert len(parts)==5
source="\n".join(p.read_text().rstrip()+"\n" for p in parts)
(ROOT/"BSixFourteenFifteenFourth.lean").write_text(source)
def pin(s):
    b=s.encode();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
inverse={"schema":"same_tuple_literal_inverses_v1","status":"AUTHOR_STATIC_ONLY_NATIVE_PENDING","rows":[
 {"parent":"SevenFourteenSevenSixteenAt","new":"SevenFourteenSevenFourthAt","parent_definition":d7,"parent_existential_body":body7,"body_pin":pin(body7),"literal_count":source.count(body7)},
 {"parent":"FifteenEightSevenFamilyEarlierAt","new":"FifteenEightSevenFourthAt","parent_definition":df,"parent_existential_body":bodyf,"body_pin":pin(bodyf),"literal_count":source.count(bodyf)}
]}
assert all(x["literal_count"]==1 for x in inverse["rows"])
(ROOT/"definition_inverse.json").write_text(json.dumps(inverse,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"source":pin(source),"parts":len(parts),"literal_bodies":2},indent=2))

