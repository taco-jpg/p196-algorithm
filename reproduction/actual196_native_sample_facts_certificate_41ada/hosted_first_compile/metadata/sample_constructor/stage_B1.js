function(S,F,H,make) {
 const {clone,json,check}=make(S,F,H);S.constructor_data_invocations++;
 const before={requirements:clone(S.requirements_pin),additions:clone(S.additions_pin),index:clone(S.index_pin),transport:clone(S.transport_pin)};
 const edits=[];
 for(const e of S.additions.additions){if(!e.content.commit)continue;const old=clone(e.content),c=clone(e.content);c.upstream_evidence_commit=c.commit;c.current_packet_path=c.path;delete c.commit;delete c.path;e.content=c;S.requirements.contents[e.row.content_key]=clone(c);edits.push({destination:e.destination,before:old,after:clone(c)});}
 S.requirements_pin=json("requirements.json",S.requirements);S.additions_pin=json("restoration_additions.json",S.additions);
 S.index.origin_requirements={bytes:S.requirements_pin.bytes,sha256:S.requirements_pin.sha256,git_blob:S.requirements_pin.git_blob};S.index_pin=json("checkout_payload_index.json",S.index);
 const t=JSON.parse(S.bodies[S.transport_pin.git_blob]);t.requirements_sha256=S.requirements_pin.sha256;t.index_sha256=S.index_pin.sha256;t.index_bytes=S.index_pin.bytes;S.transport_pin=json("checkout_transport_contract.json",t);
 check("new_locator_scope_separates_upstream_commit_from_current_path",edits.length===4&&S.additions.additions.every(e=>typeof e.content.current_packet_path==="string"&&!Object.hasOwn(e.content,"path")&&!Object.hasOwn(e.content,"commit")),{edits:4,raw_payload_identity_changes:0,checkout_tree_changed:false});
 S.locator_scope_correction=json("metadata/sample_locator_scope_correction.json",{schema:"p196-current-locator-scope-source-correction-v1",status:"CORRECTED_BEFORE_ANY_ACTIVATION",reason:"Four provenance path labels referred to current packet aliases, while their commit labels referred to upstream evidence. Both scopes are now explicit separate fields. Git blob, byte and SHA identities remain exact.",before,after:{requirements:S.requirements_pin,additions:S.additions_pin,index:S.index_pin,transport:S.transport_pin},edits,source_proof_changes:0,subject_calls:0,prior_checks_replayed:0});
 S.completed_stages.push("B1_LOCATOR_PROVENANCE_SCOPE_CORRECTED");return S;
}