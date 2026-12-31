function reviewNative61AncestryAndCustody(input){
const checks=[];const check=(label,ok)=>checks.push({label,ok:!!ok});
const canon=x=>x===undefined?"undefined":x===null?"null":Array.isArray(x)?"["+x.map(canon).join(",")+"]":typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b);
const A=input.artifacts,G=input.globals,obj=n=>A[n].object,pin=n=>A[n].pin,chain=obj("ancestry"),prior=obj("original60_ancestry"),prefix=chain.records,suffix=obj("original47_ancestry").records,rows=prefix.concat(suffix);
check("ancestry538+119",prefix.length===538&&suffix.length===119&&rows.length===657);
check("preserved501exact",prior.records.length===501&&eq(prefix.slice(-501),prior.records));
check("old119suffix-binding",eq(chain.original47_ancestry,pin("original47_ancestry"))&&eq(chain.original47_ancestry,prior.original47_ancestry)&&chain.suffix_join_commit===suffix[0].commit);
check("ancestry-count-fields",chain.prefix_record_count===538&&chain.suffix_record_count===119&&chain.full_record_count===657&&chain.preserved_prior60_prefix_count===501);
check("ancestry-head",chain.checkpoint_parent===prefix[0].commit&&obj("manifest").inspected_head===prefix[0].commit&&chain.native61_capture.head===prefix[0].commit);
check("new61limits",prefix.length<=640&&suffix.length<=128&&rows.length<=768);
check("unique657",new Set(rows.map(x=>x.commit)).size===657);
check("capture-new37",chain.native61_capture.new_records===37&&chain.native61_capture.join===prior.records[0].commit&&chain.native61_capture.final_live_activation_capture===false);
for(let i=0;i<rows.length;i++){
 const r=rows[i];check("hex:"+i,/^[0-9a-f]{40}$/.test(r.commit)&&/^[0-9a-f]{40}$/.test(r.tree)&&r.parents.every(p=>/^[0-9a-f]{40}$/.test(p)));
 check("unique-parents:"+i,new Set(r.parents).size===r.parents.length);
 check("url:"+i,r.authenticated_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/commits/"+r.commit);
 if(i+1<rows.length)check("continuous-parent:"+i,r.parents.includes(rows[i+1].commit));
 if(i<37){const a=A["metadata_"+r.commit],d=a.object;check("new-metadata-pin:"+i,eq(a.pin,r.metadata_pin));check("new-metadata-payload:"+i,d.sha===r.commit&&d.tree.sha===r.tree&&d.url===r.authenticated_url&&eq(d.parents.map(p=>p.sha),r.parents));check("new-parent-count:"+i,r.parents.length===1);}
}
const commits=new Set(rows.map(x=>x.commit));
for(let n=44;n<=60;n++)for(const k of ["ORIGINAL_HEAD","ORIGINAL_STAGE","EVIDENCE_COMMIT"])check("required-node:"+n+":"+k,commits.has(G["NATIVE"+n+"_"+k]));
for(const k of ["NATIVE43_ORIGINAL_HEAD","NATIVE43_EVIDENCE_COMMIT","NATIVE41_EVIDENCE_COMMIT"])check("earlier-required-node:"+k,commits.has(G[k]));
check("terminal39evidence",rows.at(-1).commit===G.NATIVE39_EVIDENCE_COMMIT);
const b=rows.findIndex(r=>r.commit===G.CURRENT_BRANCH_PRESERVATION_COMMIT);
check("preservation-merge-second-parent",b>=0&&rows[b].parents.length===2&&rows[b].parents[1]===G.HISTORICAL_PRESERVED_CHECKPOINT&&rows[b+1].commit===G.HISTORICAL_PRESERVED_CHECKPOINT);
const ci=obj("custody_inventory"),pm=obj("physical_map"),ge=obj("git_entries"),by=new Map(ci.entries.map(e=>[e.sha,e])),paths=new Map(pm.entries.map(e=>[e.path,e]));
check("custody2998",ci.entries.length===2998&&by.size===2998);
check("custody317",ci.additional_generation_inputs.length===317&&eq(ci.additional_generation_inputs,G.NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY));
check("custody-byte-total",ci.entries.reduce((s,e)=>s+e.pin.bytes,0)===ci.counts.raw_bytes);
check("map3044",pm.entries.length===3044&&paths.size===3044&&ge.length===3044);
check("no-live-activation-path",!pm.entries.some(e=>e.path==="research/checkpoints/494839-native311/ACTIVATE.json"));
for(let i=0;i<pm.entries.length;i++){const e=pm.entries[i];check("placement:"+i,e.mode==="100644"&&e.type==="blob"&&e.sha===e.pin.git_blob&&eq(ge[i],{path:e.path,mode:e.mode,type:e.type,sha:e.sha}));}
for(const e of ci.entries)check("custody-placement:"+e.sha,eq(paths.get(e.path),e));
for(const [n,v]of Object.entries(G))if(n==="NATIVE50_HISTORICAL_INPUT_CUSTODY"||/^NATIVE\d+_ADDITIONAL_HISTORICAL_INPUT_CUSTODY$/.test(n))for(const p of v)check("historical-custody:"+n+":"+p.git_blob,eq(by.get(p.git_blob)?.pin,p));
for(const r of rows)check("ancestry-metadata-custody:"+r.commit,eq(by.get(r.metadata_pin.git_blob)?.pin,r.metadata_pin));
for(const s of obj("selection").subjects)check("selected-source-custody:"+s.module,eq(by.get(s.source.git_blob)?.pin,s.source));
const allPins=new Map();function pins(x){if(!x||typeof x!=="object")return;if(typeof x.git_blob==="string"&&typeof x.bytes==="number"&&typeof x.sha256==="string")allPins.set(x.git_blob,x);else for(const v of Object.values(x))pins(v);}
pins(G);
const placedPins=new Map(pm.entries.map(e=>[e.sha,e.pin]));
for(const p of allPins.values())check("controller-literal-pin-custody:"+p.git_blob,eq(placedPins.get(p.git_blob),p));
for(const p of obj("interface").canonical_placements)check("canonical-placement:"+p.path,eq(paths.get(p.path)?.pin,p.pin));
check("interface-current-limits",eq(obj("interface").final_live_ancestry.limits,{prefix:640,suffix:128,total:768})&&obj("interface").final_live_ancestry.controller_assignment_required===false);
return{schema:"P196_NATIVE61_INDEPENDENT_ANCESTRY_CUSTODY_TEXT_CHECKS_V1",check_count:checks.length,controller_literal_pin_count:allPins.size,findings:checks.filter(c=>!c.ok),checks,qualification:"Immutable metadata and proposed tree-entry comparisons only. Root owns actual tree readback, final live ancestry extension, lease, and activation. All37 new metadata bodies were read;501 prior prefix and119 suffix records remain exact."};
}
