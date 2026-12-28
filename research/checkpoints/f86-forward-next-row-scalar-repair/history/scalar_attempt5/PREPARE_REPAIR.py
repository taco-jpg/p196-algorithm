import json,pathlib,re
B=pathlib.Path(__file__).resolve().parent
P=pathlib.Path('/workspace/scratch/cap-middle-scalar-r98-gate-0001/packet/targets/forward/Source.lean.txt');original=P.read_text()
ds=original.index('def ElevenTwelveNextRows');de=original.index('private theorem row_bit',ds);definition=original[ds:de].rstrip()
start=original.index('private theorem eleven_twelve_next_scalar');end=original.index('theorem actual196_',start);old=original[start:end].rstrip();header=old[:old.index(':= by')].rstrip()
body=''' := by
  have hx : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by
    clear hb hc ht hr hv hw hq hFuture
    omega
  have hA : a = 0 ∨ a = 1 := by
    clear hxlo hxhi hb hc hu ht hr hv hw hq hFuture hx
    omega
  have hB : b = 0 ∨ b = 1 := by
    clear hxlo hxhi ha hc hu ht hr hv hw hq hFuture hx hA
    omega
  have hC : c = 0 ∨ c = 1 := by
    clear hxlo hxhi ha hb hu ht hr hv hw hq hFuture hx hA hB
    omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hv <;> subst v <;>\n    simp only [Nat.reduceAdd, Nat.reduceMod] at hw <;> subst w <;>\n    simp only [Nat.reduceAdd, Nat.reduceMod] at hq <;> subst q <;>\n    unfold ElevenTwelveNextRows <;> omega
'''
repaired=header+body
source='''import P196.Foundations.LychrelDigitSums
namespace P196.Research.ForwardNextScalarIsolated
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

'''+definition+'\n\n'+repaired.replace('private theorem eleven_twelve_next_scalar','theorem forward_next_scalar',1)+'\n#print axioms forward_next_scalar\nend P196.Research.ForwardNextScalarIsolated\n'
literal=header.replace('private theorem eleven_twelve_next_scalar','theorem literal_forward_next_scalar',1)
predicate=definition.split(':=',1)[1].strip();predicate=re.sub(r'\bu\b','x',predicate)
literal=literal.replace('ElevenTwelveNextRows x v w q a b c','('+predicate+')')
names=['x','v','w','q','a','b','c','hxlo','hxhi','ha','hb','hc','hu','ht','hr','hv','hw','hq','hFuture']
audit='''import ForwardNextScalarIsolated
namespace P196.Research.ForwardNextScalarIsolatedAudit
open P196.Research.ForwardNextScalarIsolated
set_option autoImplicit false
set_option Elab.async false

'''+literal+' :=\n  forward_next_scalar '+' '.join(names)+'\n\n#print axioms literal_forward_next_scalar\nend P196.Research.ForwardNextScalarIsolatedAudit\n'
(B/'ForwardNextScalarIsolated.lean').write_text(source);(B/'ForwardNextScalarIsolatedAudit.lean').write_text(audit);(B/'ORIGINAL_DECLARATION.lean.txt').write_text(old+'\n');(B/'REPAIRED_DECLARATION.lean.txt').write_text(repaired)
full=original[:start]+repaired+'\n\n'+original[end:]
# Preserve all original whitespace outside the selected complete declaration.
full=original.replace(old,repaired.rstrip(),1);assert full.replace(repaired.rstrip(),old,1)==original
(B/'FULL_SOURCE_REPAIRED.lean.txt').write_text(full)
(B/'INPUT_OBJECT_BINDINGS.json').write_text('{}\n')
driver=pathlib.Path('/workspace/scratch/cap-normal-sixteen-exit-0002/verify_three_stages.py').read_text().replace('NormalSixteenExit','ForwardNextScalarIsolated').replace("names=['same_normal_sixteen_exit','same_u26_nine_one_nine_forces_twelve']","names=['forward_next_scalar']")
(B/'verify_three_stages.py').write_text(driver)
(B/'SOURCE_SCOPE.json').write_text(json.dumps({'original_candidate':'33a40f0d6e29e30468052e870c3408e3ef05fc3d','actual_progress_snapshot':'Diagnostic7b8b14d5 exited SIGKILL after 444.86519901499923 seconds; last marker BEGIN15 eleven_twelve_next_scalar, no BEGIN16, no object. This local source-preserving diagnostic localizes its own unfinished declaration; no historical provider culprit is inferred.','change':'Only private15 proof body isolates finite bounds and substitutes emitted values before arithmetic-only simplification and omega on the fully grounded cases.','public_statement_changed':False,'full_consumer_compiled':False,'P196':'UNDECIDED'},indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'full_source_bytes':len(full.encode()),'scalar_arguments':len(names),'full_stage_started':False}))
