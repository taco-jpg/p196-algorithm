from pathlib import Path
import json,hashlib,re
B=Path(__file__).resolve().parent
original=(B/'IncomingEleventh.original-r1.lean.txt').read_text()
r3=(B/'IncomingEleventh.r3.lean.txt').read_text()
helpers=r3[r3.index('private theorem five_predecessor_split'):r3.index('private theorem eleventh_from_tenth')]+(B/'SCALAR_HELPERS.r4.lean.txt').read_text()+'\n'
body=(B/'PROOF_BODY.r4.lean.txt').read_text()+'\n\n'
start=original.index('private theorem eleventh_from_tenth')
proof=original.index(' := by\n',start)+len(' := by\n')
end=original.index('theorem physical_three_growths_eleventh',proof)
repaired=original[:start]+helpers+original[start:proof]+body+original[end:]
def types(s):
 out={}
 for m in re.finditer(r'^(?:private )?theorem ([A-Za-z0-9_]+)',s,re.M):
  j=s.index(' := by',m.start());out[m.group(1)]=s[m.start():j]
 return out
oldtypes=types(original);newtypes=types(repaired)
assert all(newtypes[k]==v for k,v in oldtypes.items())
assert repaired[repaired.index('theorem physical_three_growths_eleventh'):]==original[end:]
(B/'IncomingEleventh.r4.lean.txt').write_text(repaired)
diag=repaired[:repaired.index('theorem physical_three_growths_eleventh')].replace('set_option maxHeartbeats 4000000','set_option maxHeartbeats 100000')+'\nend P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh\n'
(B/'work/P196/Direct196Nongrowth/IncomingEleventhPrivateR4Diagnostic.lean').write_text(diag)
receipt={'status':'SOURCE_REPAIR_DIAGNOSTIC_PENDING','source_bytes':len(repaired.encode()),'source_sha256':hashlib.sha256(repaired.encode()).hexdigest(),'audit_sha256':hashlib.sha256((B/'ImportedAudit.original-r1.lean.txt').read_bytes()).hexdigest(),'original_theorem_types_unchanged':list(oldtypes),'all_public_theorems_bodies_unchanged':True,'new_private_scalar_helpers':len(newtypes)-len(oldtypes),'repair':'Replace only private eleventh_from_tenth proof with small scalar lemmas and exact physical equation substitutions. Full public proof suffix and all original theorem types unchanged.','native_acceptance':False}
(B/'R4_PREPARATION.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
