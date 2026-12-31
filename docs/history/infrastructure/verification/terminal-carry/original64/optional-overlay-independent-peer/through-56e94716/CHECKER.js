/* Immutable text/data comparisons only; no Python/guard/source execution. */
function reviewOptionalOverlay64(raw){
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

const H={textPin,equal};
const first=(function optionalOverlayRepairChecks(raw,H){
 const eq=H.equal,Cs=[],C=(label,ok)=>Cs.push({label,ok:!!ok}),J=k=>JSON.parse(raw[k].raw);
 const inv=J("inverse"),plan=J("plan"),inventory=J("inventory"),manifest=J("manifest"),selection=J("selection"),overlay=J("overlay"),admission=J("admission");
 const parent=raw.parent.raw,helper=raw.helper.raw,constants={};
 for(const m of parent.matchAll(/^([A-Z][A-Z0-9_]*)\s*=\s*(.+)$/gm)){
   try{const z=m[2];constants[m[1]]=z.startsWith("json.loads(")?JSON.parse(JSON.parse(z.slice(11,-1))):JSON.parse(z);}catch{}
 }
 const facts=constants.NATIVE62_FROZEN_COHORT_FACTS,groups=plan.source_review_authorities.new_groups;
 const pos=parent.indexOf("def continuation62_guard("),end=parent.indexOf("\ndef ",pos+1),old=parent.slice(pos,end+1);
 C("authentic complete historical function",old===inv.full_before);
 C("original function hash",eq(H.textPin(old),inv.before));
 C("current complete helper",helper===inv.full_after&&eq(H.textPin(helper),inv.after));
 C("exact two operations",inv.operations.length===2);
 let forward=old;
 for(let i=0;i<inv.operations.length;i++){const op=inv.operations[i];C("forward span"+i,forward.slice(op.offset,op.offset+op.before.length)===op.before);forward=forward.slice(0,op.offset)+op.after+forward.slice(op.offset+op.before.length);}
 let reverse=helper;
 for(let i=inv.operations.length-1;i>=0;i--){const op=inv.operations[i];C("reverse span"+i,reverse.slice(op.offset,op.offset+op.after.length)===op.after);reverse=reverse.slice(0,op.offset)+op.before+reverse.slice(op.offset+op.after.length);}
 C("full forward equality",forward===helper);C("full inverse equality",reverse===old);
 C("historical name retained",old.startsWith("def continuation62_guard("));
 C("new name disjoint",helper.startsWith("def continuation62_optional_overlay64_guard(")&&!parent.includes("def continuation62_optional_overlay64_guard("));
 C("missing packet checked before lookup",helper.indexOf('require(current["packet"] in groups')<helper.indexOf('group=groups[current["packet"]]'));
 C("optional presence check explicit",helper.includes('if "current_overlay" in group:\n            expected_authority["current_overlay"]=group["current_overlay"]'));
 C("entire dictionary comparison retained",helper.includes('current["source_review_authority"]==expected_authority'));
 C("mandatory canonical overlay retained",helper.includes('group["canonical_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN'));
 C("all-group canonical equality retained",helper.includes('all(group["canonical_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN'));
 C("no optional default introduced",!helper.includes('.get("current_overlay"')&&!helper.includes("except KeyError"));
 C("manifest complete source dictionaries",eq(manifest.subjects,inventory.subjects)&&eq(selection.subjects,inventory.subjects));
 C("facts complete group dictionary",eq(facts.source_review_authorities,plan.source_review_authorities));
 C("facts group order",eq(Object.keys(groups),facts.new_source_group_order));
 C("facts peer IDs",eq(Object.values(groups).map(x=>x.independent_peer.git_blob),facts.new_source_peer_ids));
 C("plan exact peer pins",eq(plan.source_peer_pins,Object.values(groups).map(x=>x.independent_peer)));
 C("plan exact metadata pins",eq(plan.source_metadata_pins,facts.source_metadata_pins));
 const absentGroups=[],absentIndices=[],allNew=inventory.subjects.filter(x=>x.partition==="new_math"),projectionRows=[];
 for(const [name,g]of Object.entries(groups)){
   C("group required fields "+name,["author_index","author_api","independent_peer","canonical_disposition_overlay"].every(k=>Object.hasOwn(g,k)));
   C("group canonical exact "+name,eq(g.canonical_disposition_overlay,constants.NATIVE62_SOURCE_STATUS_OVERLAY_PIN));
   for(const k of ["author_index","author_api","independent_peer"]){const v=g[k];C("group authentic identity shape "+name+"."+k,!!v&&/^[0-9a-f]{40}$/.test(v.git_blob)&&Number.isInteger(v.bytes)&&v.bytes>0&&/^[0-9a-f]{64}$/.test(v.sha256));}
   if(!Object.hasOwn(g,"current_overlay"))absentGroups.push(name);
   else C("group exact overlay custody "+name,plan.source_metadata_pins.some(p=>eq(p,g.current_overlay)));
 }
 for(const s of allNew){
   const g=groups[s.packet];C("subject known packet "+s.index,!!g);
   const authority=s.source_review_authority,keys=["source","author_index","author_api","independent_peer"];
   if(Object.hasOwn(g,"current_overlay"))keys.push("current_overlay");else absentIndices.push(s.index);
   C("subject exact authority keyset "+s.index,eq(Object.keys(authority).sort(),keys.slice().sort()));
   C("subject same source "+s.index,eq(authority.source,s.source));
   for(const k of keys.filter(k=>k!=="source"))C("subject exact authority "+s.index+"."+k,eq(authority[k],g[k]));
   C("subject exact canonical disposition "+s.index,eq(g.canonical_disposition_overlay,overlayPin()));
   C("subject unchanged kind "+s.index,s.status==="POST_ORIGINAL61_NEW_MATH_UNINVOKED"&&s.original61_index===null);
   projectionRows.push({index:s.index,module:s.module,packet:s.packet,authority_keys:keys,packet_specific_overlay_present:Object.hasOwn(g,"current_overlay")});
 }
 function overlayPin(){return constants.NATIVE62_SOURCE_STATUS_OVERLAY_PIN;}
 C("exact eight groups",Object.keys(groups).length===8);
 C("exact fifteen new dictionaries",allNew.length===15);
 C("only R13_R14 omit optional",eq(absentGroups,["R13","R14"]));
 C("only indices62_65 omit optional",eq(absentIndices,[62,63,64,65]));
 for(const [name,g]of Object.entries(plan.source_review_authorities.repairs)){
   C("repair required overlay "+name,Object.hasOwn(g,"current_overlay")&&eq(g.current_overlay,overlayPin()));
   C("repair overlay in metadata "+name,plan.source_metadata_pins.some(x=>eq(x,g.current_overlay)));
 }
 C("canonical overlay file binding",eq(raw.overlay.pin,overlayPin()));
 C("source admission subject projection",eq(admission.subjects,inventory.subjects.map(s=>({index:s.index,module:s.module,source:s.source,partition:s.partition,peer:s.source_review_authority.independent_peer??null}))));
 C("source admission count data",eq(admission.counts,facts.admission_counts));
 C("source exact current inventory counts",eq(inventory.counts,facts.inventory_counts)&&eq(selection.counts,facts.inventory_counts));
 return {checks:Cs,projectionRows,constants};
})(raw,H);
const second=(function remainingProjectionChecks(raw,H,c){
 const checks=[],C=(label,ok)=>checks.push({label,ok:!!ok}),eq=H.equal,J=k=>JSON.parse(raw[k].raw);
 const m=J("manifest"),inventory=J("inventory"),plan=J("plan"),bundle=J("bundle"),oldm=J("old_manifest"),oldplan=J("old_plan"),record=J("record"),index=J("old_index"),overlay=J("overlay"),revisions=J("revisions"),peer=J("peer"),ledger=J("ledger"),facts=c.NATIVE62_FROZEN_COHORT_FACTS;
 const rows=overlay.original61_source_dispositions,files=new Map(index.files.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
 const sourceMap=new Map(bundle.sources.map(x=>[x.module,x])),known=new Set(m.providers.map(x=>x.module).concat(["Lean","Std"])),consumed=new Set(ledger.consumed_source_ids);
 C("all71 source bundle coverage",sourceMap.size===71&&bundle.sources.length===71&&m.subjects.length===71);
 C("all source dictionaries literal",eq(m.subjects,inventory.subjects));
 C("restore-only1073",m.providers.length===1073&&m.provider_count===1073&&m.provider_raw_bytes===738961256);
 C("global756 identity set",consumed.size===756&&ledger.count===756);
 C("no source collision",m.subjects.every(s=>!consumed.has(s.source.git_blob)&&!m.providers.some(p=>p.source.git_blob===s.source.git_blob)));
 for(const s of m.subjects){
   const b=sourceMap.get(s.module);
   C("full source exists "+s.index,!!b);
   if(!b)continue;
   C("source identity "+s.index,eq(H.textPin(b.full_source),s.source)&&eq(b.source,s.source));
   const imports=b.full_source.split(/\r?\n/).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
   C("literal imports "+s.index,eq(imports,s.imports)&&eq(b.imports,s.imports));
   C("topological imports "+s.index,s.imports.every(x=>known.has(x))&&!known.has(s.module));
   C("module exact source path "+s.index,s.relative_source===s.module.replaceAll(".","/")+".lean"&&b.relative_source===s.relative_source);
   C("exact source audits "+s.index,eq(s.audits,b.audits));known.add(s.module);
 }
 C("audit count542",m.subjects.reduce((z,s)=>z+s.audits.length,0)===542&&facts.audit_count===542);
 C("source bytes1131729",m.subjects.reduce((z,s)=>z+s.source.bytes,0)===1131729&&facts.source_bytes===1131729);
 const pass=[0,1,4,5,6,8,9,24,25,26,31,33,35,36,44,46,49,53,73,74],repair=[2,7,37,51],blocked=Array.from({length:76},(_,i)=>i).filter(i=>!pass.includes(i)&&!repair.includes(i));
 C("original76 and exact partition",rows.length===76&&oldm.subjects.length===76&&blocked.length===52);
 C("plan exact current target IDs",eq(plan.target_git_blobs,m.subjects.map(x=>x.source.git_blob))&&eq(plan.post61_targets,m.subjects.slice(56).map(x=>x.source.git_blob)));
 C("plan public scope",plan.schema==="P196_NATIVE62_MEASURED_CONTINUATION_V1"&&plan.status==="ROOT_FROZEN_UNACTIVATED");
 for(const [key,name]of[["selection","NATIVE62_SELECTION_PIN"],["original61_record","NATIVE61_RECORD_PIN"],["original61_manifest","NATIVE61_ORIGINAL_MANIFEST_PIN"],["original61_selection","NATIVE61_SELECTION_PIN"],["original61_continuation","NATIVE61_CONTINUATION_PIN"],["accepted_registry","NATIVE62_REGISTRY_PIN"],["cumulative_consumption","NATIVE62_CUMULATIVE_PIN"],["adoption61","NATIVE62_ADOPTION_PIN"],["native61_terminal_consumption","NATIVE62_CUMULATIVE_PIN"],["candidate_inventory","NATIVE62_CANDIDATE_INVENTORY_PIN"],["measured_repairs","NATIVE62_MEASURED_REPAIRS_PIN"],["current_source_dispositions","NATIVE62_SOURCE_STATUS_OVERLAY_PIN"]])C("postlookup exact plan."+key,eq(plan[key],c[name]));
 C("original61 exact batch",eq(plan.original61_original_batch,record.batch));
 C("original61 invocation count",plan.original61_controller_invocations===1&&plan.original61_source_invocations===24&&plan.accepted_provider_invocations===0&&plan.unchanged_consumed_reentry_authorized===false);
 C("canonical61 adoption already authorized",record.adoption_authorized===true&&record.root_adoption_required===false&&record.counts.proposed_accepted_after===1073&&record.counts.proposed_consumed_after===756);
 C("original target array76",plan.original61_targets.length===76);
 for(let i=0;i<76;i++){
   const t=plan.original61_targets[i],s=oldm.subjects[i],r=rows[i],isPass=pass.includes(i),isRepair=repair.includes(i),isBlocked=blocked.includes(i);
   C("original target common fields "+i,t.native===61&&t.index===i&&t.module===s.module&&eq(t.original_source,s.source)&&t.original_classification===r.classification&&t.original_status===r.raw_status&&t.source_invocations===(isBlocked?0:1)&&eq(t.evidence,c.NATIVE61_RECORD_PIN)&&typeof t.reason==="string"&&t.reason.trim().length>0);
   if(isPass)C("passed original restore only "+i,t.disposition==="ADOPTED_PROVIDER"&&t.current_source===null&&t.revision_pin===null&&r.classification==="CONSUMED_COMPLETE_PASS"&&r.raw_status==="PASS");
   if(isRepair){const j=facts.revision_positions[String(i)];C("rejected original fresh successor "+i,t.disposition==="MEASURED_REPAIR"&&eq(t.current_source,m.subjects[j].source)&&eq(t.revision_pin,c.NATIVE62_MEASURED_REPAIRS_PIN)&&r.classification==="CONSUMED_COMPLETE_REJECTED"&&r.raw_status==="REJECTED");}
   if(isBlocked){
     C("uninvoked exact original receipt "+i,t.disposition==="UNCHANGED_UNENTERED"&&eq(t.current_source,s.source)&&t.revision_pin===null&&eq(t.original_uninvoked,files.get("originals/source_"+i+"/UNINVOKED.json"))&&r.classification==="EXPLICIT_UNINVOKED"&&r.raw_status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER");
     const hits=m.subjects.filter(x=>eq(x.source,s.source));C("uninvoked one current target "+i,hits.length===1);
     if(hits.length===1){const q=hits[0];C("unchanged original dictionary "+i,q.original61_index===i&&eq(q.historical_source_metadata,s)&&eq(q.original61_disposition,r)&&["module","relative_source","source","imports","audits"].every(k=>eq(q[k],s[k])));}
   }
 }
 C("repair peers complete current authority",eq(peer.current_disposition_overlay,c.NATIVE62_SOURCE_STATUS_OVERLAY_PIN)&&peer.peers.length===2&&peer.counts.headers_preserved===64&&peer.counts.audits_preserved===39);
 for(const spec of revisions.subjects){
   const authority=plan.source_review_authorities.repairs[spec.author],after=m.subjects[spec.current_index],before=oldm.subjects[spec.original_index];
   C("repair authority exact "+spec.original_index,eq(spec.author_inverse,authority.author_inverse)&&eq(spec.independent_peer,authority.independent_peer)&&eq(spec.current_binding_overlay,authority.current_overlay));
   C("repair metadata exact "+spec.original_index,eq(spec.original_source,before.source)&&eq(spec.successor_source,after.source)&&eq(spec.original_evidence,rows[spec.original_index].files["RECEIPT.json"]));
   C("repair exact source review dictionary "+spec.original_index,eq(after.source_review_authority,{source:after.source,author:spec.author,author_inverse:authority.author_inverse,author_api:authority.author_api,independent_peer:authority.independent_peer,current_overlay:authority.current_overlay}));
 }
 C("legacy holds and routing preserved",plan.inherited_original44_held_count===170&&oldplan.inherited_original44_held_count===170&&eq(plan.exclusive_routing,oldplan.exclusive_routing));
 C("plan audit and byte fields",plan.audit_count===facts.audit_count&&plan.source_bytes===facts.source_bytes);
 C("plan exact disposition counts",eq(plan.disposition_counts,{ADOPTED_PROVIDER:20,MEASURED_REPAIR:4,UNCHANGED_UNENTERED:52,POST61_NEW_MATH:15,HELD:0}));
 for(const [key,name]of[["historical_input_custody","NATIVE50_HISTORICAL_INPUT_CUSTODY"],["historical_control_inventory","NATIVE50_HISTORICAL_CUSTODY_PIN"],...Array.from({length:12},(_,i)=>["native"+(50+i)+"_input_custody","NATIVE"+(51+i)+"_ADDITIONAL_HISTORICAL_INPUT_CUSTODY"])])C("plan custody "+key,eq(plan[key],c[name]));
 C("all exact source peer authorities",eq(plan.source_review_authorities,facts.source_review_authorities)&&plan.source_peers_closed===true);
 C("separate std and stock consumption preserved",eq(plan.separate_std_consumed_ids,oldplan.separate_std_consumed_ids)&&eq(plan.separate_std_consumed_ids,c.NATIVE59_STD_CONSUMED_IDS)&&eq(plan.separate_stock_consumed_ids,c.NATIVE60_STOCK_CONSUMED_IDS)&&plan.separate_std_provider_additions===0&&plan.separate_stock_provider_additions===0&&plan.native61_consumed_count===756&&plan.global_consumed_count===756);
 return checks;
})(raw,H,first.constants);
const checks=[...first.checks,...second];return {schema:'P196_NATIVE64_OPTIONAL_OVERLAY_INDEPENDENT_CHECKS_V1',count:checks.length,failures:checks.filter(x=>!x.ok),projectionRows:first.projectionRows,checks};
}
