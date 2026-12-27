#!/usr/bin/env python3
"""Create an additive archive revision after Root supplied new completed evidence."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/scratch/ab208c869d0b')
old=R/'recovery/build_fifth_original_archive.py'
new=R/'recovery/build_fifth_original_archive_revision1.py'
assert not new.exists()
s=old.read_text();original=s;edits=[]
def replace(a,b):
 global s
 assert s.count(a)==1,(a,s.count(a))
 s=s.replace(a,b);edits.append({'old':a,'new':b})
replace("D=R/'recovery/fifth_original_archive'","D=R/'recovery/fifth_original_archive/revision1'")
replace(" ('seven_eleven_finite_audit_continuation2_failed','seven_eleven_finite_corridor_native/audit_continuation2',[0,0,-9])]"," ('seven_eleven_finite_audit_continuation2_failed','seven_eleven_finite_corridor_native/audit_continuation2',[0,0,-9]),\n ('actual_paired_terminal_attempt1','actual_paired_terminal_native/attempt1',[0,0,0])]")
replace(" ('twelve_immediate_selected','f3aceb9432e5d5fa9b69a0c90db8c0705c982442')]"," ('twelve_immediate_selected','f3aceb9432e5d5fa9b69a0c90db8c0705c982442'),\n ('twelve_immediate_selected_r1','89aad0ec74c72094b605e6b774bea45457ad7009')]")
replace(" 'ROOT_AUDIT_CONTINUATION_REVIEW.json']"," 'ROOT_AUDIT_CONTINUATION_REVIEW.json','ACTUAL_PAIRED_ROOM_THREE_ACTIVATION_1.json',\n 'build_twelve_immediate_selected_r1.py','build_fifth_original_archive.py','revise_fifth_original_archive.py']")
replace(" assert len(objects)==6"," assert len(objects)==7")
replace(" add('controls/recovery/build_fifth_original_archive.py',Path(__file__),'archive_builder')"," add('controls/recovery/'+Path(__file__).name,Path(__file__),'archive_builder')")
replace(" sources=[]"," for n in ['MANIFEST.json','ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json']:\n  add('previous_archive5_version0/'+n,R/'recovery/fifth_original_archive'/n,'immutable_prior_archive_version_reference')\n sources=[]")
replace("j=json.loads((d/'SOURCE_PACKET.json').read_text());prefix='new_sources/'+j['module'].split('.')[-1]","j=json.loads((d/'SOURCE_PACKET.json').read_text());prefix='new_sources/'+j['module'].split('.')[-1]+('/source-repair-r1' if folder.endswith('_r1') else '')")
replace("if '/' not in n or folder=='twelve_immediate_selected':","if '/' not in n or folder.startswith('twelve_immediate_selected'):")
replace("root_session=64144,scope='actual13Terminal original'","root_session=80725,scope='actual13RoomThree original'")
replace("pending_reviews_not_claimed=['odd_five_return_review','opposite_nine_pair_ancestor_review']","pending_reviews_not_claimed=['odd_five_return_review','opposite_nine_pair_ancestor_review','twelve_immediate_selected_r1_review','actual_paired_terminal_original_review']")
replace("new_target_objects=6,source_packets","new_target_objects=7,source_packets")
t=s
for e in reversed(edits):
 assert t.count(e['new'])==1
 t=t.replace(e['new'],e['old'])
assert t==original
new.write_text(s)
def pin(s):
 b=s.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
d=R/'recovery/fifth_original_archive/revision1';d.mkdir(parents=True,exist_ok=True)
(d/'BUILDER_DELTA.json').write_text(json.dumps(dict(schema='p196-fifth-archive-additive-revision-v1',original_builder=pin(original),current_builder=pin(s),forward_inverse_exact=True,edits=edits,reason='Root supplied completed actual13Terminal and U12 proof-only R1 after immutable Library version 0 was sealed; version 0 and all original evidence remain unchanged.',accepted_count_unchanged=235),indent=2)+'\n')
print(json.dumps({'builder':pin(s),'exact_inverse_edits':len(edits)}))
