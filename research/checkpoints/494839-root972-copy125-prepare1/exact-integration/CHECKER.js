function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function copy125IntegrationReview(X,H){
 const rows=[],ck=(check,v)=>rows.push({check,pass:!!v}),eq=H.equal,J=w=>JSON.parse(w.raw),core=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 for(const group of ["author","external"])for(const [n,w]of Object.entries(X[group]))ck("full input identity "+group+"/"+n,eq(H.textPin(w.raw),core(w.pin)));
 const A=X.author,E=X.external,I=J(A.interface),peer=J(E.peer_index),proposal=J(E.freeze_proposal),D=J(E.freeze_inverse),Q=J(E.doc_correction),oldApi=J(A.api),newApi=J(E.doc_successor),fi=J(E.freeze_review);
 ck("same original author index",eq(peer.author_index,A.index.pin));ck("whole peer selected controller",peer.selected_controller===A.controller.pin.git_blob);ck("whole peer selected authority",peer.selected_authority===A.authority.pin.git_blob);ck("whole peer selected workflow",peer.selected_workflow===A.workflow.pin.git_blob);
 ck("existing peer exact counts",peer.comparisons===603&&peer.failed_comparisons===0&&peer.manual_assessments===26&&peer.control_code_findings===0&&peer.documentation_qualifications===1);
 ck("closed peer subject/source status",peer.status==="CLOSED_SOURCE_CONTROL_REVIEW_WITH_DOCUMENTATION_SCOPE_CORRECTION"&&peer.native_calls===0&&peer.ref_mutations===0);
 ck("full peer review pin retained",peer.files.some(x=>x.git_blob===E.peer_review.pin.git_blob&&eq(core(x),E.peer_review.pin)));
 ck("proposal base interface",proposal.base_interface===A.interface.pin.git_blob&&eq(D.base_interface,A.interface.pin));
 ck("proposal base independent peer",proposal.base_closed_peer===E.peer_index.pin.git_blob&&D.base_peer===E.peer_index.pin.git_blob);
 ck("unselected proposal exact scope",proposal.status==="UNSELECTED_ARTIFACT_PROPOSAL_ONLY_NOT_FROZEN_NOT_ACTIVATED"&&proposal.workflow_executions===0&&proposal.ref_mutations===0);
 ck("documentation original/current identities",eq(Q.original_api,A.api.pin)&&eq(Q.proposed_api,E.doc_successor.pin));
 const reconstructed=JSON.parse(A.api.raw);Object.assign(reconstructed.execution_boundary,Q.exact_added_fields);
 ck("documentation exactly three added fields",Object.keys(Q.exact_added_fields).length===3&&eq(reconstructed,newApi));
 ck("three synthetic gate probes distinct from actual prepare",newApi.execution_boundary.synthetic_fixture_run_gate_probes===3&&newApi.execution_boundary.actual_preparation_run_function_calls===0&&newApi.execution_boundary.target_run_function_calls===0);
 for(const k of ["controller","authority","workflow","fixture_worker","prepare_worker","fixture_plan","copy_plan"])ck("documentation unchanged "+k,eq(core(Q.unchanged[k]),A[k].pin));
 ck("freeze exactly three documents/five fields",D.changes.length===3&&D.changes.reduce((n,x)=>n+x.changes.length,0)===5);
 for(let i=0;i<3;i++){const k=["authority","controller","workflow"][i],op=D.changes[i],old=A[k].raw,neu=E["proposed_"+k].raw;ck("freeze before "+k,eq(op.before,A[k].pin));ck("freeze after "+k,eq(op.after,E["proposed_"+k].pin));let s=old;for(const c of op.changes){ck("unique forward "+k+"/"+c.before.slice(0,32),s.split(c.before).length===2);s=s.replace(c.before,c.after);}ck("whole forward "+k,s===neu);for(const c of [...op.changes].reverse()){ck("unique reverse "+k+"/"+c.after.slice(0,32),s.split(c.after).length===2);s=s.replace(c.after,c.before);}ck("whole reverse "+k,s===old);}
 const au=J(A.authority),nu=J(E.proposed_authority);const expected={...au,status:"ROOT_FROZEN_COPY125_PREPARATION",execution_authorized:true};
 ck("exact authority two-field normalization",eq(expected,nu));
 ck("target/checker permissions remain false",nu.target_execution_authorized===false&&nu.checker_execution_authorized===false&&nu.canonical_pool_admission===false&&nu.source_compiler_calls===0&&nu.provider_compiler_calls===0&&nu.checker_calls===0);
 const assigned=(raw,name)=>JSON.parse(raw.match(new RegExp("^\\s*"+name+"=(.+)$","m"))[1]);
 ck("controller binds exact frozen authority",eq(core(assigned(E.proposed_controller.raw,"AUTHORITY_PIN")),E.proposed_authority.pin));
 ck("workflow binds exact frozen controller",eq(core(assigned(E.proposed_workflow.raw,"CONTROLLER_PIN")),E.proposed_controller.pin));
 ck("controller frozen status",E.proposed_controller.raw.includes('PLAN_STATUS="ROOT_FROZEN_COPY125_PREPARATION"'));
 const M=J(A.map),AP=J(A.append),entries=[...M.entries,...AP.entries],em=new Map(entries.map(x=>[x.path,x]));
 ck("author map143+5/148unique",M.entries.length===143&&AP.entries.length===5&&em.size===148);
 ck("append exact base map",eq(AP.base_map,A.map.pin));
 ck("map excludes live activation",!em.has(I.activation_path)&&M.activation_file_included===false);
 ck("seven exact prepared files",D.stage_files.length===7);
 const replacements=new Map(D.changes.map(x=>[x.path,x.after]));
 for(const s of D.stage_files){const original=em.get(s.path);ck("stage file existed "+s.path,!!original);ck("stage unchanged mode "+s.path,s.mode==="100644"&&s.type==="blob");const wanted=replacements.get(s.path)??{git_blob:original.sha,bytes:original.bytes,sha256:original.sha256};ck("stage exact chosen pin "+s.path,eq(core(s.pin),core(wanted)));}
 ck("existing workflow path retained",D.stage_files.some(x=>x.path===I.workflow_path)&&D.changes[2].path===I.workflow_path);
 ck("activation remains Root-owned",I.activation.sole_added_file===I.activation_path&&I.activation.workflow_run_number===1&&I.activation.attempt===1&&I.activation.target_execution_authorized===false);
 ck("unchanged125 counts/scope",I.scope.provider_pairs===125&&I.scope.fixture_tests===16&&I.scope.regression_tests===17&&I.scope.restored_files===1747&&I.scope.prepared_context_files===253);
 ck("Root972 native ownership retained",proposal.existing_target_owner==="Root972"&&proposal.existing_workflow_owner==="Root494839");
 ck("distinct proposal delta peer exact",fi.status==="UNSELECTED_PROPOSAL_REVIEWED_NOT_ACTIVATED"&&fi.failures===0&&fi.checks===52&&fi.assessments===8);
 return {schema:"P196_COPY125_EXISTING_PEER_AND_PROPOSED_FREEZE_INTEGRATION_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),whole_peer_reused:E.peer_index.pin.git_blob,proposal_only:true,source_execution:0,fixture_execution:0,provider_execution:0,checker_execution:0,original_endpoint_requests:0,ref_mutations:0};
}
function copy125IntegrationStageReview(X,H){
 const rows=[],ck=(check,v)=>rows.push({check,pass:!!v}),eq=H.equal,J=w=>JSON.parse(w.raw),core=p=>({git_blob:p.git_blob??p.sha,bytes:p.bytes,sha256:p.sha256});
 const M=[...J(X.author.map).entries,...J(X.author.append).entries],D=J(X.external.freeze_inverse),S=X.stage,old=new Map(M.map(x=>[x.path,x])),now=new Map(S.entries.map(x=>[x.path,x])),changed=new Set(D.changes.map(x=>x.path));
 ck("complete172 unique staged paths",S.entries.length===172&&now.size===172&&S.count===172);
 ck("all148 author paths retained",M.every(x=>now.has(x.path)));
 ck("exactly145 author entries literal",M.filter(x=>!changed.has(x.path)).length===145&&S.unchanged_author_entries===145);
 for(const e of M)if(!changed.has(e.path))ck("unchanged author map entry "+e.path,eq(e,now.get(e.path)));
 for(const d of D.changes)ck("exact root freeze replacement "+d.path,eq(core(now.get(d.path)),core(d.after)));
 const pins=new Map();for(const e of M)pins.set(e.sha,core(e));for(const w of Object.values(X.external))pins.set(w.pin.git_blob,core(w.pin));for(const r of X.attachment_readbacks){pins.set(r.pin.git_blob,core(r.pin));ck("extra full readback "+r.role,r.exact===true&&eq(core(r.pin),core(r.computed)));}
 for(const e of S.entries){ck("mapped exact identity "+e.path,eq(core(e),pins.get(e.sha)));ck("contained ordinary blob "+e.path,e.mode==="100644"&&e.type==="blob"&&!e.path.split("/").some(x=>x===".."||x==="")&&(e.path.startsWith(S.root+"/")||e.path===J(X.author.interface).workflow_path));}
 ck("no activation file anywhere",!S.activation_file_included&&!S.entries.some(e=>e.path.endsWith("/ACTIVATE.json")));
 ck("same original API remains physical",now.get(S.root+"/FULL_PREPARATION_API.json")?.sha===X.author.api.pin.git_blob);
 ck("scope successor additive only",now.get(S.root+"/reused-independent-peer/API_SCOPE_SUCCESSOR_PROPOSED.json")?.sha===X.external.doc_successor.pin.git_blob);
 ck("base peer retained exact",now.get(S.root+"/reused-independent-peer/INDEX.json")?.sha===X.external.peer_index.pin.git_blob);
 ck("distinct proposal peer retained exact",now.get(S.root+"/proposed-freeze-distinct-peer/INDEX.json")?.sha===X.external.freeze_review.pin.git_blob);
 ck("proposed bytes not operative",S.status==="REVIEWED_PROPOSED_BYTES_REQUIRES_ROOT_SELECTION_NOT_ACTIVATED"&&S.ref_mutations===0);
 return {schema:"P196_COPY125_REUSED_PEER_STAGE_INTEGRATION_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),scope:"Exact staged map and already-closed peer reuse; no duplicate whole-control claim",source_execution:0,provider_execution:0,checker_execution:0,fixture_execution:0,ref_mutations:0};
}
function review(X){const H={textPin,equal};return {bindings:copy125IntegrationReview(X,H),stage:copy125IntegrationStageReview(X,H)};}
