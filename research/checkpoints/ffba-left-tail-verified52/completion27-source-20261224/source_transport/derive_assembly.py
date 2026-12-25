from pathlib import Path
import json,hashlib,re
H=Path(__file__).resolve().parent
template=Path('/workspace/scratch/ffba608bf883/provenance/completion24_source_preparation/assemble.py')
s=template.read_text()
for a,b in [('Completion24','Completion27'),('completion24','completion27'),('Completion23','Completion26'),('completion23','completion26'),('source23','source26'),('original23','original26'),('failures23','failures26'),('accepted352','accepted394'),('accepted337','accepted380'),('accepted15','accepted14'),('original15','original14'),('exact352','exact394'),('Exact352','Exact394'),('prior337','prior380'),('Original337','Original380'),('full116','full154')]:
 s=s.replace(a,b)
for a,b in [(352,394),(337,380),(15,14),(33,24),(16,14),(4,6),(12,8)]:
 s=re.sub(r'\b'+str(a)+r'\b',str(b),s)
s=s.replace('PROV=HERE.parent',"PROV=Path('/workspace/scratch/ffba608bf883/provenance')")
s=s.replace("OLD=PROV/'completion26_source_preparation/frozen'","OLD=Path('/tmp/p196_completion26_source_preparation/frozen')")
pins={
 'bf74f3f68e72b78098d356a1d29288ca2ca94ff83902f8f65c540a2f4ebfa405':'fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477',
 'e7bac3c2e46115d6bb5769ab49d4a4f8eaf1d757ea64388f69ce32e6fa0aae1a':'fc33d29aeb0463d512b9a7e66a254ebbb6741a7f54e890cbc1c672d65bad0d52',
 'f98cb3937009cd83001e59d6e8ceec6763bbf4ff0452f6c807713eed8939ea4b':'7d20425ad35742cf1f990803b6a54194e5914cf2979e01cae7f07eec9f46458a',
 'bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77':'3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b',
 '893f9a5e2bd720c1625cb2d515b9b3de1c09772a6fa32a10578b3ff5490aa2cd':'023afd4fd4687dd6bb56a7e4dad3e8ccc2faea1c113f6bb7aaf56774637eb26b',
 '7045cb45bac0f18d4920e9f6a6c2a0f43d5c951e8140930bd28f250c7e713b8f':'62f1595d37080cfd8c1c6ee5983f68bebae5f20e772923996461a105234d44fe'}
for a,b in pins.items():s=s.replace(a,b)
lib=Path('/tmp/p196_completion26_terminal_51719063285/original_library_preservation_receipt.json').read_bytes()
(H/'inputs/context/original26_library_preservation_receipt.json').write_bytes(lib)
s=s.replace('accepted14_library_preservation_receipt.json','original26_library_preservation_receipt.json')
s=s.replace('4abf220d2737fe15fc27bfeef8ccb409655fe716979a67af2b3b7920db950921',hashlib.sha256(lib).hexdigest())
s=s.replace('51701830893','51719063285').replace('159824839353','159881058905').replace('17814918344','17822782833')
s=s.replace('9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57','7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0')
for line in ["put('source_transport/stage_inputs.py',read(HERE/'stage_inputs.py'))\n","put('source_transport/add_reviewed_late_sources.py',read(HERE/'add_reviewed_late_sources.py'))\n"]:s=s.replace(line,'')
s=s.replace("prior_rows={r['module']:r for r in prior['pairs']}","prior_rows={r['module']:r for r in prior['pairs']}\nneed(core['pairs'][:380]==prior['pairs'],'Prior ordered380 tuple prefix differs')\nroot_expected=js(TERM/'root_expected394_pairs.json')\nneed(sorted(core['pairs'],key=lambda r:r['module'])==sorted(root_expected,key=lambda r:r['module']),'Independent Root394 tuples differ')")
s=s.replace("need(all(coverage.get(r['module']) for r in targets),'Missing independent review coverage')","need(all(coverage.get(r['module']) for r in targets),'Missing independent review coverage')\nfor r in targets:need(any(r['source_sha256'] in files[n].decode() for n in coverage[r['module']]),'Current source hash absent from adopted reviews: '+r['module'])")
anchor="put('endpoint_statements.json',enc("
at=s.index(anchor)
s=s[:at]+"old_headers={r['endpoint']:r['verbatim_header'] for r in js(OLD/'endpoint_statements.json')['endpoints']}\nfor h in endpoint_headers:\n    if h['module'] in old_rows:need(h['verbatim_header']==old_headers[h['endpoint']],'Original endpoint type changed: '+h['endpoint'])\n"+s[at:]
s=s.replace("put('context/completion26_gate.json',gate_raw)","put('context/completion26_gate.json',gate_raw)\nput('context/root_expected394_pairs.json',read(TERM/'root_expected394_pairs.json'))")
s=s.replace("put('manifest.json',enc(manifest))","manifest['scope']['reviewed_preventive_new_sources']=sum(r['provenance']['scope']=='reviewed_preventive_new_source' for r in targets)\nput('manifest.json',enc(manifest))")
s=s.replace("put('validation.json',enc(validation))","validation.update({'accepted_object_reads':0,'approved_lexer_sha256':'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764','independent_root394_tuple_map_exact':True,'prior380_order_and_original14_source_object_import_tuples_exact':True,'all_original_audited_headers_unchanged':True,'all_current_source_hashes_in_adopted_reviews':True,'all_original_blocked_sources_byte_unchanged':unchanged_blocked_count,'preventive_new_sources':sum(r['provenance']['scope']=='reviewed_preventive_new_source' for r in targets)})\nput('validation.json',enc(validation))")
findings=[
 'The fourteen original nonpasses are selected: six reviewed actual-failure successors, seven unchanged blocked sources and one reviewed preventive blocked successor.',
 'Fourteen reviewed new sources join the same actual physical trace, including the original head14 terminal16 factor and its same-C reverse-carry contradiction.',
 'The fourteen original accepted modules are supplied through exact394. No accepted source is selected for a new proof.',
 'The three preventive new-source deltas preserve their original source-only history and have no invented compilation failure.',
 'Every selected ordered import closes over exact394 and the new topological source order. All original endpoint headers are unchanged.',
 'Word-only controls retain their explicit scope. All own strict compilations, same-object replay and endpoint audits remain pending.']
s=s.replace("put('source_interface_review.json',enc(aggregate))","aggregate['findings']="+repr(findings)+"\nput('source_interface_review.json',enc(aggregate))")
s=s.replace('Only the sixteen original','Only the fourteen original').replace('All four actual','All six actual').replace('The fifteen original','The fourteen original').replace('Four actual failures','Six actual failures').replace('Twelve actual blocked','Eight actual blocked')
(H/'assemble.py').write_text(s)
print(json.dumps({'assembler_bytes':len(s.encode()),'assembler_sha256':hashlib.sha256(s.encode()).hexdigest()}))
