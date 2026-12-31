(function(P){function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}
;return (function finalBindings(P,H){
 const rows=[],ck=(check,v)=>rows.push({check,pass:!!v}),eq=H.equal,get=p=>P.bag[typeof p==="string"?p:p.git_blob].raw,J=p=>JSON.parse(get(p)),pin=e=>({git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});
 const A=J(P.refs.final_api),I=J(P.refs.final_index),F=J(P.refs.final_interface),M=J(P.refs.final_map),E=J(P.refs.final_append),O=J(P.refs.final_handoff),W=J(P.refs.workflow_inverse),D=J(P.data_inverse),m=J(P.base.manifest),t=J(P.base.template),c=get(P.base.controller),iv=J(P.base.inverse);
 for(const [k,p]of Object.entries({...P.refs,data_inverse:P.data_inverse,review:P.author_review,checks:P.author_checks}))ck("final identity "+k,eq(H.textPin(get(p)),p));
 for(const k of ["controller","authority","manifest","selection","workflow"])for(const[n,x]of [["API",A],["INDEX",I],["interface",F],["handoff",O]])ck(n+" "+k,eq(x[k],P.bag[P.base[k]].pin));
 for(const[n,x]of [["API",A],["INDEX",I],["interface",F],["map",M],["handoff",O]])ck(n+" counts",eq(x.counts,m.counts));
 for(const[n,x]of [["API",A],["INDEX",I],["map",M],["handoff",O]])ck(n+" interface",eq(x.interface,P.refs.final_interface));
 ck("API and index joined",eq(I.api,P.refs.final_api)&&eq(M.index,P.refs.final_index)&&eq(O.api,P.refs.final_api)&&eq(O.index,P.refs.final_index));
 ck("complete map joins",eq(O.map,P.refs.final_map)&&eq(E.base_map,P.refs.final_map));
 ck("same API dependencies",eq(A.controller_inverse,P.bag[P.base.inverse].pin)&&eq(A.parent,iv.parent)&&eq(A.source_bundle,m.source_bundle)&&eq(A.public_types,m.public_types)&&eq(A.source_reviews,m.source_reviews));
 const block=(r,n)=>{const ls=r.split("\n"),st=ls.findIndex(x=>x.startsWith("def "+n+"("));let e=st+1;while(e<ls.length&&(!ls[e]||/^\s|^#/.test(ls[e])))e++;return ls.slice(st,e).join("\n").trimEnd()+"\n";};
 ck("23 old body contracts",A.preserved_functions.length===23);
 for(const x of A.preserved_functions){ck("old body "+x.name,eq(H.textPin(block(iv.complete_before,x.name)),x.parent));ck("current preserved body "+x.name,eq(H.textPin(block(c,x.name)),x.current)&&eq(x.current,x.parent)&&x.literal_equal===true);}
 for(const x of A.current_changed_functions){ck("whole changed body "+x.name,x.complete_current_body===block(c,x.name)&&eq(H.textPin(x.complete_current_body),x.current));ck("whole former body "+x.name,eq(H.textPin(block(iv.complete_before,x.name)),x.parent));}
 ck("new helper contract",eq(H.textPin(get(A.new_function.source)),A.new_function.source)&&c.includes(get(A.new_function.source))&&block(c,A.new_function.name).trimEnd()===get(A.new_function.source).trimEnd()&&eq(A.new_function.source,A.quarantine_helper));
 ck("workflow exact before",eq(H.textPin(W.complete_before),W.parent)&&get(W.parent)===W.complete_before);
 ck("workflow exact after",eq(H.textPin(W.complete_after),W.current)&&W.complete_after===get(P.base.workflow));
 const p1=W.complete_before.match(/^\s*CONTROLLER_PIN=.+$/m)[0],p2=W.complete_after.match(/^\s*CONTROLLER_PIN=.+$/m)[0];
 const l1="name: P196 Root494839 original guard5 with seventeen exact cache restores",l2="name: P196 Root494839 original guard6 with same-object NFA audit";
 const s1="      - name: Restore seventeen exact objects, compile four sources, and audit 59 new public types",s2="      - name: Restore seventeen providers, audit quarantined NFA, compile four sources and audit sixty new types";
 ck("workflow whole forward generation pin labels",W.complete_before.replaceAll("original-guard5","original-guard6").replace(l1,l2).replace(p1,p2).replace(s1,s2)===W.complete_after);
 ck("workflow whole reverse",W.complete_after.replace(l2,l1).replace(p2,p1).replace(s2,s1).replaceAll("original-guard6","original-guard5")===W.complete_before);
 ck("bootstrap read-only and no checkout",W.complete_after.includes("  contents: read\n  actions: read")&&!W.complete_after.includes("actions/checkout"));
 ck("bootstrap HTTPS and token strip",W.complete_after.includes('if not newurl.startswith("https://")')&&W.complete_after.includes('nxt.remove_header("Authorization")'));
 ck("bootstrap whole controller hash",W.complete_after.includes("assert identity(raw)==CONTROLLER_PIN"));
 ck("three full metadata pairs",eq(D.pairs.map(x=>x.name),["selection","manifest","authority"]));
 for(const p of D.pairs){
  ck(p.name+" old bytes hash",eq(H.textPin(p.complete_before),p.parent));
  ck(p.name+" new bytes hash",eq(H.textPin(p.complete_after),p.current)&&p.complete_after===get(P.base[p.name]));
  let x=JSON.parse(p.complete_before);
  for(const [i,o]of p.changes.entries()){let n=x;for(const k of o.path.slice(0,-1))n=n[k];const k=o.path.at(-1);ck(p.name+" forward "+i,Object.hasOwn(n,k)===o.before_present&&(!o.before_present||eq(n[k],o.before)));if(o.after_present)n[k]=o.after;else delete n[k];}
  ck(p.name+" full forward",eq(x,JSON.parse(p.complete_after)));
  for(const [i,o]of [...p.changes].reverse().entries()){let n=x;for(const k of o.path.slice(0,-1))n=n[k];const k=o.path.at(-1);ck(p.name+" reverse "+i,Object.hasOwn(n,k)===o.after_present&&(!o.after_present||eq(n[k],o.after)));if(o.before_present)n[k]=o.before;else delete n[k];}
  ck(p.name+" full reverse",eq(x,JSON.parse(p.complete_before)));
 }
 const all=[...M.entries,...E.entries],by=new Map(all.map(e=>[e.path,e]));
 ck("56+2 distinct entries",M.entry_count===56&&M.entries.length===56&&E.entries.length===2&&E.total_author_entries===58&&by.size===58);
 ck("no live activation",!by.has(F.paths.activation)&&E.activation_included===false);
 for(const e of all){
  ck("safe file "+e.path,e.mode==="100644"&&e.type==="blob"&&!e.path.startsWith("/")&&!e.path.split("/").some(x=>x==="."||x==="..")&&!e.path.includes("\\"));
  if(e.path.endsWith(".olean"))ck("original binary pin without download",e.role==="literal_quarantined_object_not_yet_ready"&&eq(pin(e),F.quarantine.object)&&eq(F.quarantine.object,O.original_quarantine_object));
  else ck("whole text carrier "+e.path,!!P.bag[e.sha]&&eq(H.textPin(get(e.sha)),pin(e))&&P.bag[e.sha].readback===true);
 }
 for(const k of ["controller","authority","manifest","selection","workflow"])ck("canonical physical "+k,eq(pin(by.get(F.paths[k])),P.bag[P.base[k]].pin));
 for(const r of m.build_order){ck("physical source "+r.module,eq(pin(by.get(M.root+"/sources/"+r.relative_source+".txt")),r.source));ck("physical driver "+r.module,eq(pin(by.get(M.root+"/type_drivers/"+r.public_type_audit.relative_source+".txt")),r.public_type_audit.source));}
 ck("physical corrected quarantine driver",eq(pin(by.get(M.root+"/type_drivers/"+m.quarantined_public_type_audit.relative_source+".txt")),m.quarantined_public_type_audit.source));
 ck("historical author controls preserved",by.get(M.root+"/AUTHOR_DISABLED_CONTROLLER.py").sha===P.base.controller&&by.get(M.root+"/AUTHOR_DISABLED_AUTHORITY.json").sha===P.base.authority&&by.get(M.root+"/WORKFLOW_AUTHOR.yml.txt").sha===P.base.workflow);
 ck("exact three freeze replacement paths",eq([...M.root_replacements].sort(),[F.paths.controller,F.paths.authority,F.paths.workflow].sort()));
 const ops=F.root_freeze_operations,ra=JSON.parse(P.freeze.frozen.authority.raw),assign=(raw,n)=>JSON.parse(raw.match(new RegExp("^\\s*"+n+"=(.+)$","m"))[1]);
 ck("exact five interface operations",eq(ops.map(x=>[x.file,x.field||x.assignment]),[["AUTHORITY.json","status"],["AUTHORITY.json","execution_authorized"],["CONTROLLER.py","PLAN_STATUS"],["CONTROLLER.py","AUTHORITY_PIN"],["workflow","CONTROLLER_PIN"]]));
 ck("Root authority obeys interface",ra.status===ops[0].after&&ra.execution_authorized===ops[1].after);
 ck("Root controller obeys interface",assign(P.freeze.frozen.controller.raw,"PLAN_STATUS")===ops[2].after&&eq(assign(P.freeze.frozen.controller.raw,"AUTHORITY_PIN"),P.freeze.frozen.authority.pin));
 ck("Root workflow obeys interface",eq(assign(P.freeze.frozen.workflow.raw,"CONTROLLER_PIN"),P.freeze.frozen.controller.pin));
 ck("handoff frozen pins",O.root_freeze_reported_in_coordination.controller===P.freeze.frozen.controller.pin.git_blob&&O.root_freeze_reported_in_coordination.authority===P.freeze.frozen.authority.pin.git_blob&&O.root_freeze_reported_in_coordination.workflow===P.freeze.frozen.workflow.pin.git_blob&&O.root_freeze_reported_in_coordination.inverse===P.freeze.inverse.pin.git_blob);
 ck("once-only protocol",F.activation_protocol.workflow_run_number===1&&F.activation_protocol.run_attempt===1&&F.activation_protocol.activation_is_single_added_file_child_of_stage===true&&F.activation_protocol.automatic_retry_allowed===false);
 for(const k of ["controller","authority","manifest","selection","workflow"])ck("disabled template "+k,eq(t[k],P.bag[P.base[k]].pin));
 ck("original unusable qualification retained",J(F.quarantine.original_qualified_receipt).status==="IMPORT_TYPE_AUDIT_REJECTED"&&J(F.quarantine.original_qualified_receipt).usable_fresh_object===false);
 ck("no execution claim",A.source_or_provider_execution===0&&F.source_execution===0&&D.execution===0&&W.execution===0);
 return {schema:"P196_FRONTIER_GUARD6_FINAL_BINDINGS_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),source_or_controller_execution:0,binary_or_original_endpoint_requests:0,qualification:"Full text/API/map identity review; binary carrier bound through exact Root custody, no independent binary or runtime claim."};
})(P,{textPin,equal});})
