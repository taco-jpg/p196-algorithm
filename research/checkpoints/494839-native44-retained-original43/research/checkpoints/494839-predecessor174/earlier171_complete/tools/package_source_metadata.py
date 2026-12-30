#!/usr/bin/env python3
"""Exact metadata serialization only; no proof or recurrence execution."""
import base64,gzip,hashlib,json,pathlib
R=pathlib.Path('/dev/shm/semantic_preimage171_earlier_closure');G=R/'generated'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(p,v):
 p=G/p;p.parent.mkdir(parents=True,exist_ok=True)
 b=(json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode() if not isinstance(v,(str,bytes)) else v.encode() if isinstance(v,str) else v
 p.write_bytes(b);return pin(b)
def fp(p):return pin((G/p).read_bytes())
old=json.loads((G/'OLD_FINITE_CALLED_API.json').read_text())
for rec in old['sources']:
 p=pathlib.Path('/workspace/scratch/494839441414/frontier_third_negative_certificate/generated/source/P196/W20ScalarT240')/(rec['module'].split('.')[-1]+'.lean.txt')
 b=p.read_bytes();assert pin(b)==rec['pin'];write(rec['path'],b)
for n in ['generate_finite_sources.py','generate_actual_source.py','check_saved_source_metadata.py','package_source_metadata.py']:write('tools/'+n,(R/n).read_bytes())
trans={}
for name in ['AUTHOR_COMPARISON.json','DECLARATIONS.json','IMPORTS_AND_QUALIFICATIONS.json']:
 b=(G/name).read_bytes();z=gzip.compress(b,compresslevel=9,mtime=0);assert gzip.decompress(z)==b
 parts=[];tag=name.removesuffix('.json')
 for i,start in enumerate(range(0,len(z),49152)):
  p=f'transport/{tag}/PART_{i:03}.gz.b64.txt'
  parts.append({'path':p,**write(p,base64.b64encode(z[start:start+49152])+b'\n'),'gzip_start':start,'gzip_end':min(len(z),start+49152)})
 desc={'schema':'p196-lossless-gzip-base64-transport-v1','logical_file':name,'whole':pin(b),'gzip':pin(z),'encoding':'Concatenate decoded base64 bytes in part order, gunzip, verify complete logical pin.','parts':parts,'counts':{'parts':len(parts)},'qualification':'Original metadata bytes only; no mathematical execution.'}
 p=f'transport/{tag}/TRANSPORT.json';trans[name]={'path':p,**write(p,desc),'whole':pin(b)}
api={'schema':'p196-preimage171-earlier75-complete-api-index-v1','status':'SOURCE_ONLY_NOT_INVOKED','own_declarations':{'count':739,'whole':fp('DECLARATIONS.json'),'transport':trans['DECLARATIONS.json'],'record_chunks':fp('DECLARATION_INDEX.json')},'generic_and_actual_called':{'count':48,**fp('GENERIC_CALLED_API.json')},'inherited_finite_called':{'count':191,**fp('OLD_FINITE_CALLED_API.json')},'source_index':fp('COMPLETE_SOURCE_INDEX.json'),'public_statements':fp('PUBLIC_STATEMENTS.json'),'qualification':'Full declarations preserve all types, bodies, intervals and exact source pins; no compilation claim.'}
write('COMPLETE_API_INDEX.json',api)
write('ARGUMENT.md','''# Four earlier-negative choices for preimage171

The endpoint caps_preimage171_earlier_codes_excluded assumes capsB, an original base, width at least15, the SAME actual CaseFacts0, the retained phase27 prefix and phase36 fifth13. It concludes H23(12) differs from H24(12). An original15/selected16 wrapper is separately parent-authored.

RowFacts supplies every actual u,v:Fin19 and eta:Fin2 under the linked phase21 carry equation. Nineteen fixed-u certificates exhaust those quantifiers. No canonical saved witness substitutes for an actual witness.

Equal H23/H24 are both0 or both1. Actual H22 then gives codes0/1 or6/7. Zero branches use a one-extra cover; one branches use the exhaustive one-or-two-extra cover. Every forced phase22/23/24 implication retains the source carry gate, partialEdgeB with the same actual inlet, and target guard.

All5118 inlet obligations remain finite implications, including all510 absent saved edges. Forced branches enter the unforced one/two union at25. Same-row transports continue to53, where both forests are empty. Old finite proofs are reused through destination extension and source append. The existing31-stage actual guard bundle is reused, and trimming is tied to the longer actual output.

The reviewed extraction executed once. Source generation and33460 author checks compare saved rows/masks/links and source bytes only;310 API identity checks are separate. No Lean, recurrence, feasibility query, native invocation or original-payload acquisition occurs here. Compilation and current dependency acceptance remain future obligations.
''')
counts={'sources':75,'own_declarations':739,'generic_called_apis':48,'inherited_finite_called_apis':191,'prints':344,'finite_parts':100,'author_static_checks':33460,'generic_api_identity_checks':310,'new_unforced_one':1971,'new_unforced_two':22,'forced_one':28,'forced_two':538,'saved_bit_obligations':5118,'absent_edge_finite_obligations':510,'graph_nodes':863,'graph_edges':2065}
extract={'index':'914ec769cad01823e5e060e03948fe1ab15ccacb','handoff':'73a861e1ffb1aad65168db2b770af5d1378accd5','result':pin((R/'extraction_attempt01/RESULT_DATA.json').read_bytes()),'source':'c70e8b324d2d5cc73daea6e38aa68a3157539c88','peer':'4ae529dc6b61872e98e156b4f385fe016bd9b89e'}
execution={'new_model_calls':0,'new_searches':0,'lean_invocations':0,'native_invocations':0,'original_payload_acquisitions':0}
remaining=['Independent parent source/math/API peer.','Native elaboration and explicit current dependency repair/restoration binding.','Original15/selected16 composition is a separate parent source.']
manifest={'schema':'p196-preimage171-earlier75-author-manifest-v1','status':'AUTHOR_COMPLETE_SOURCE_ONLY_INDEPENDENT_PEER_PENDING','counts':counts,'source_index':fp('COMPLETE_SOURCE_INDEX.json'),'finite73_source_index':fp('SOURCE_INDEX.json'),'actual':fp('source/P196/W20ScalarT240/Terminal22Preimage171EarlierActual.lean.txt'),'complete_api':fp('COMPLETE_API_INDEX.json'),'declarations':trans['DECLARATIONS.json'],'comparison':trans['AUTHOR_COMPARISON.json'],'imports':trans['IMPORTS_AND_QUALIFICATIONS.json'],'partitions':fp('PARTITIONS.json'),'actual_assembly':fp('ACTUAL_ASSEMBLY.json'),'support_packet':fp('provenance/SUPPORT_HANDOFF.json'),'original_extraction':extract,'claim':'Same-row CaseFacts0, caps/base, width15, phase27 prefix and phase36 fifth imply H23(12) differs from H24(12).','remaining_obligations':remaining,'execution':execution}
write('MANIFEST.json',manifest)
entries=[]
for p in sorted(G.rglob('*')):
 if p.is_file() and str(p.relative_to(G)) not in set(trans) and p.name not in ['INDEX.json','HANDOFF.json','ARTIFACTS_TO_PUBLISH.json','PUBLICATION.json']:
  entries.append({'path':str(p.relative_to(G)),**pin(p.read_bytes())})
index={'schema':'p196-preimage171-earlier75-full-author-index-v1','status':'COMPLETE_EXACT_SOURCE_AND_METADATA_INDEX','entries':entries,'files':len(entries),'logical_files':trans,'manifest':fp('MANIFEST.json'),'counts':counts,'qualification':'Logical comparisons, declarations and imports are lossless in ordered parts. Other indexed files are complete physical blobs. No compilation receipt.'}
write('INDEX.json',index)
handoff={'schema':'p196-preimage171-earlier75-author-handoff-v1','status':'SOURCE_ONLY_NOT_INVOKED','index':fp('INDEX.json'),'manifest':fp('MANIFEST.json'),'source_index':manifest['source_index'],'actual':manifest['actual'],'api':manifest['complete_api'],'counts':counts,'local_root':str(R),'original_extraction':extract,'mathematical_claim':manifest['claim'],'remaining_obligations':remaining,'execution':execution}
write('HANDOFF.json',handoff)
todo=entries+[{'path':n,**fp(n)}for n in ['INDEX.json','HANDOFF.json']];write('ARTIFACTS_TO_PUBLISH.json',todo)
print(json.dumps({'counts':counts,'manifest':fp('MANIFEST.json'),'index':fp('INDEX.json'),'handoff':fp('HANDOFF.json'),'files':len(todo),'transport':trans},indent=2))
