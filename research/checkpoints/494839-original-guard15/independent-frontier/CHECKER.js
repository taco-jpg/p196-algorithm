function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}


function checkGuard15Structural(x,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:Boolean(pass)}),eq=H.equal;
 const inv=(name,d,before,after,opkey,prekey="before",postkey="after")=>{let f=d[prekey],r=d[postkey];for(const [i,e] of d[opkey].entries()){C(name+" forward "+i,f.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);f=f.slice(0,e.before_start_utf16)+e.after+f.slice(e.before_start_utf16+e.before.length);}for(const [i,e] of [...d[opkey]].reverse().entries()){C(name+" reverse "+i,r.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);r=r.slice(0,e.after_start_utf16)+e.before+r.slice(e.after_start_utf16+e.after.length);}C(name+" whole forward",f===after);C(name+" whole reverse",r===before);}
 const mi=JSON.parse(x.mainInverse.raw),vi=JSON.parse(x.validationInverse.raw),ci=JSON.parse(x.controllerInverse.raw);
 inv("main",mi,mi.before_text,x.main.raw,"operations","before_text","after_text");
 C("main donor embedded",x.parent.raw.includes(mi.before_text));C("main current embedded",x.controller.raw.includes(x.main.raw));
 inv("validation",vi,vi.before,x.validation.raw,"edits");
 inv("controller",ci,x.parent.raw,x.controller.raw,"edits");
 C("exact inverse parent",ci.before===x.parent.raw);C("exact inverse current",ci.after===x.controller.raw);
 C("exact current validation",x.controller.raw.includes(x.validation.raw));C("exact current main",x.controller.raw.includes(x.main.raw));
 C("exact closed eight restorer",x.controller.raw.includes(x.restore.raw));C("exact closed held restorer",x.controller.raw.includes(x.held.raw));
 const block=(text,name,kind="def")=>{const lines=text.split("\n"),i=lines.findIndex(v=>v.startsWith(kind+" "+name+(kind==="def"?"(":"")));if(i<0)throw Error("missing "+name);let j=i+1;for(;j<lines.length;j++){const l=lines[j];if(l.trim()&&/^\S/.test(l)&&!l.startsWith("#"))break;}return lines.slice(i,j).join("\n").trimEnd();};
 for(const n of ci.preserved_functions)C("historical literal function "+n,block(x.parent.raw,n)===block(x.controller.raw,n));
 C("literal SafeRedirect",block(x.parent.raw,"SafeRedirect","class")===block(x.controller.raw,"SafeRedirect","class"));
 C("function set exact",eq([...x.controller.raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(v=>v[1]).sort(),[...x.parent.raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(v=>v[1]).concat(ci.added).sort()));
 return checks;
}

function checkGuard15Current(x,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:Boolean(pass)}),E=H.equal,P=v=>({git_blob:v.git_blob,bytes:v.bytes,sha256:v.sha256}),eqp=(a,b)=>!!a&&!!b&&E(P(a),P(b));
 const parse=w=>JSON.parse(w.raw),m=parse(x.manifest),s=parse(x.selection),a=parse(x.authority),t=parse(x.types),pt=parse(x.parentTypes),g=parse(x.graph),o=parse(x.overlay),sb=parse(x.sourceBundle),inf=parse(x.interface),pc=x.parentControls,rd=parse(x.restoreDescriptor),qd=parse(x.heldDescriptor);
 const txt=sha=>{const w=x.texts[sha];if(!w)throw Error("missing text "+sha);return w.raw;};
 const val=(d,path)=>path.reduce((v,k)=>v[k],d);
 const currentPins={manifest:x.manifest,selection:x.selection,authority:x.authority,source_bundle:x.sourceBundle,public_types:x.types,dependency_graph:x.graph,parent_overlay:x.overlay};
 for(const [name,w] of Object.entries(currentPins))C("current physical "+name,eqp(H.textPin(w.raw),w.pin));
 for(const [name,entry] of Object.entries(x.dataInverses)){const d=entry.doc;let f=d.before,r=d.after;for(const [i,e] of d.edits.entries()){C(name+" inverse forward region "+i,f.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);f=f.slice(0,e.before_start_utf16)+e.after+f.slice(e.before_start_utf16+e.before.length);}for(const [i,e] of [...d.edits].reverse().entries()){C(name+" inverse reverse region "+i,r.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);r=r.slice(0,e.after_start_utf16)+e.before+r.slice(e.after_start_utf16+e.after.length);}C(name+" whole forward",f===d.after);C(name+" whole reverse",r===d.before);C(name+" after pin",eqp(H.textPin(d.after),d.after_pin));C(name+" before pin",eqp(H.textPin(d.before),d.before_pin));C(name+" current bytes",d.after===currentPins[name].raw);}
 C("four exact source identities",E(s.build_order.map(v=>v.source.git_blob),["752614f4228a1aede337be5e664337eadc2417c4","7f936e101ca5302e15ba6db468b45552b60f08bf","ef765111a1e7460437be1e8f6bb6c9da36d4753b","e67ae14b81e0967a82232ce15b3f208a91065dfc"]));
 C("manifest exact selection pin",eqp(m.selection,x.selection.pin));C("authority exact manifest pin",eqp(a.manifest,x.manifest.pin));C("authority exact selection pin",eqp(a.selection,x.selection.pin));
 C("entire build order",E(m.build_order,s.build_order));
 for(const k of ["counts","limits","source_reviews","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","guard14_restoration","guard14_quarantine","quarantined_public_type_audit","current_dependency_bindings","current_parent_selection_overlay"]){C("selection/manifest "+k,E(s[k],m[k]));C("authority/manifest "+k,E(a[k],m[k]));}
 for(const k of ["source_bundle","public_types"])C("selection/manifest "+k,E(s[k],m[k]));
 for(const k of ["runtime","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration","prior_core_public_type_audit","prior_guard3_public_type_audits","prior_guard4_public_type_audits","prior_guard6_public_type_audits","prior_guard7_public_type_audits","prior_guard8_public_type_audits","prior_guard9_public_type_audits","prior_guard10_public_type_audits","prior_guard11_public_type_audits","prior_guard12_public_type_audits","prior_guard13_public_type_audits","historical_guard10_computational_probe"]){C("historical manifest literal "+k,E(m[k],pc.manifest[k]));}
 const expectedCounts={restored_fresh_objects:53,restored_object_bytes:42191024,restored_original_ordered_axioms:484,prior_imported_public_types:457,quarantined_original_objects:1,quarantined_object_bytes:147528,quarantined_imported_type_audits_max:1,quarantined_public_types:10,quarantined_ordered_audits:8,quarantined_proof_source_recompilations:0,dependency_cache_sources:0,new_guard_sources:4,source_processes_max:4,new_guard_ordered_axioms:31,total_source_ordered_axioms:31,source_bytes:36742,imported_type_audits_max:5,new_public_types:40,bounded_computational_sources:0,bounded_computational_eval_commands:0,prior_guard14_public_types:63};
 for(const [k,v] of Object.entries(expectedCounts))C("fixed count "+k,m.counts[k]===v);
 C("unchanged exact limits",E(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 C("disabled authority",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false);
 C("authority selected IDs",E(a.source_ids,s.build_order.map(v=>v.source.git_blob))&&E(a.new_guard_source_ids,a.source_ids)&&a.dependency_cache_source_ids.length===0);
 for(const [k,v] of Object.entries({dependency_cache_rebuild_authorized:false,restored_provider_compiler_invocations:0,historical_registry_or_ledger_writes:0,automatic_retry_allowed:false,separate_official_object_checker:false,prior_imported_type_audit_reexecutions:0,quarantined_proof_source_recompilations:0,quarantined_imported_type_audit_invocations_max:1}))C("authority policy "+k,a[k]===v);
 C("source totals bytes",s.build_order.reduce((n,v)=>n+v.source.bytes,0)===36742);C("source totals audits",s.build_order.reduce((n,v)=>n+v.audits.length,0)===31);C("source totals types",s.build_order.reduce((n,v)=>n+v.public_type_count,0)===40);
 const oldg=JSON.parse(x.dataInverses.dependency_graph.doc.before);
 C("45 prior graph providers literal",E(g.providers.slice(0,45),oldg.providers));
 for(const [i,row] of rd.rows.entries()){const p=g.providers[45+i];C("new ready provider "+i,p.module===row.module&&eqp(p.source,row.source)&&eqp(p.object,row.object)&&p.status==="PASS_COPIED_NO_REENTRY");}
 C("ready provider object bytes",g.providers.reduce((n,v)=>n+v.object.bytes,0)===42191024);
 C("graph fixed counts",E(g.counts,{providers:53,quarantined:1,selected:4,modules:58,selected_import_edges:6,missing:0,cycles:0}));
 C("provider uniqueness",new Set(g.providers.map(v=>v.module)).size===53);
 C("held not in ready graph",!g.providers.some(v=>v.module===qd.module));
 const priorConsumed=new Set(parse(x.consumption).consumed_source_ids);
 for(const b of x.historicalBatches)for(const row of b.results||[])if(row.source?.git_blob)priorConsumed.add(row.source.git_blob);
 for(const p of g.providers)priorConsumed.add(p.source.git_blob);priorConsumed.add(qd.source.git_blob);
 C("distinct source identities",new Set(s.build_order.map(v=>v.source.git_blob)).size===4);
 const providerByModule=Object.fromEntries(g.providers.map(v=>[v.module,v])),selectedByModule=Object.fromEntries(s.build_order.map(v=>[v.module,v]));
 let edges=[];
 for(const [i,target] of s.build_order.entries()){
  const tag="subject "+i,source=sb.rows[i],api=parse(x.texts[target.author_api.git_blob]),peer=parse(x.texts[target.independent_peer.git_blob]),driver=target.public_type_audit,dr=txt(driver.source.git_blob),ty=t.new_modules[i],apiSubject=api.subject||api.subjects[i-2],publicRows=api.public_types||apiSubject.public_declarations;
  C(tag+" order",target.index===i&&target.new_subject_index===i&&source.module===target.module&&ty.module===target.module);
  C(tag+" source identity",eqp(H.textPin(source.full_source),target.source)&&eqp(source.source,target.source)&&eqp(ty.source,target.source));
  C(tag+" API whole source",apiSubject.source_text===source.full_source);
  C(tag+" exact imports",E([...source.full_source.matchAll(/^import\s+(\S+)/gm)].map(v=>v[1]),target.imports));
  C(tag+" exact options",E([...source.full_source.matchAll(/^set_option .+$/gm)].map(v=>v[0]),target.options));
  C(tag+" literal source audits",E([...source.full_source.matchAll(/^#print axioms .+$/gm)].map(v=>v[0]),target.literal_ordered_audits));
  C(tag+" audit label/expected full-name binding",target.literal_ordered_audits.every((v,j)=>{const n=v.slice(14);return n===target.audits[j]||target.module+"."+n===target.audits[j];}));
  C(tag+" no prior consumed source",!priorConsumed.has(target.source.git_blob));
  C(tag+" source-only status",target.role==="new_guard_source"&&target.partition==="new_original_target_source"&&target.status==="FRESH_NEW_SOURCE_UNCOMPILED");
  C(tag+" source API binding",eqp(val(api,target.source_authority_binding.api_source_path),target.source));
  C(tag+" source peer binding",eqp(val(peer,target.source_authority_binding.peer_source_path),target.source)&&peer.status===target.source_authority_binding.peer_status);
  const driverPeer=parse(x.texts[target.driver_authority.independent_peer.git_blob]);
  C(tag+" driver peer binding",eqp(val(driverPeer,target.driver_authority.peer_driver_path),driver.source)&&driverPeer.status===target.driver_authority.peer_status);
  C(tag+" driver bytes",eqp(H.textPin(dr),driver.source));
  C(tag+" same driver across selections",E(driver,m.new_source_public_type_audits[i])&&E(driver,m.public_type_audits_by_module[target.module])&&E(driver,t.drivers[i]));
  C(tag+" driver audit commands",E([...dr.matchAll(/^#print axioms .+$/gm)].map(v=>v[0]),driver.literal_ordered_audits));
  C(tag+" driver expected emitted audits",E(driver.audits,target.audits));
  C(tag+" driver literal versus full labels",driver.literal_ordered_audits.every((v,j)=>{const n=v.slice(14);return n===driver.audits[j]||target.module+"."+n===driver.audits[j];}));
  C(tag+" complete type count",ty.rows.length===target.public_type_count&&publicRows.length===target.public_type_count&&(dr.match(/^example\b/gm)||[]).length===target.public_type_count);
  C(tag+" API driver literal",dr===(api.imported_type_driver?.source_text||apiSubject.driver_text));
  for(const [j,row] of ty.rows.entries()){
   const ar=publicRows[j],qualified=ar.qualified_name;C(tag+" type "+j+" name",row.name===qualified);
   C(tag+" type "+j+" full type",row.full_type===ar.full_type);
   C(tag+" type "+j+" whole header",row.complete_type_header===ar.full_header);
   C(tag+" type "+j+" source header",source.full_source.slice(row.source_start_utf16,row.source_start_utf16+row.complete_type_header.length)===row.complete_type_header);
   const rendered=(i===3&&(j===2||j===3))?row.full_type.replace("((m - 2) / 2)\n","((m - 2) / 2);\n"):row.full_type;C(tag+" type "+j+" complete driver example",dr.includes(row.example)&&row.example.includes(rendered));
   C(tag+" type "+j+" author declaration",source.full_source.includes(row.author_declaration.full_declaration)&&row.author_declaration.full_header===row.complete_type_header);
  }
  for(const dep of target.imports){const p=providerByModule[dep],n=selectedByModule[dep];C(tag+" ordered dependency "+dep,!!p||!!n&&n.index<i);if(p)edges.push({from:target.module,to:dep,kind:"ACTUAL_QUALIFIED_PROVIDER",source:p.source,object:p.object});else if(n)edges.push({from:target.module,to:dep,kind:"EARLIER_SELECTED_NEW_SOURCE",index:n.index,source:n.source});}
  const gs=g.selected[i];C(tag+" graph selected",gs.index===i&&gs.module===target.module&&eqp(gs.source,target.source)&&E(gs.imports,target.imports)&&gs.partition===target.partition);
 }
 C("exact six import edges",E(g.selected_import_edges,edges));
 C("selected overlay edges",E(o.current_selected_dependencies,edges.filter(v=>v.kind==="EARLIER_SELECTED_NEW_SOURCE")));
 C("overlay never native acceptance",o.status==="CURRENT_SELECTION_BINDINGS_NOT_NATIVE_ACCEPTANCE"&&o.source_execution===0&&o.provider_replay===0);
 for(const key of ["core","prior_guard3_passed_modules","prior_guard4_passed_modules","prior_guard6_passed_modules","prior_guard7_passed_modules","prior_guard8_passed_modules","prior_guard9_passed_modules","prior_guard10_passed_modules","prior_guard11_passed_modules","prior_guard12_passed_modules","prior_guard13_passed_modules"])C("retained prior type block "+key,E(t[key],pt[key]));
 const originalIndices=[0,1,2,3,4,6,7,8];
 C("new prior type rows match original eight",E(t.prior_guard14_passed_modules,originalIndices.map(i=>pt.new_modules[i])));
 C("new prior type receipts exact",E(m.prior_guard14_public_type_audits,rd.rows.map(v=>({module:v.module,descriptor:v.type_descriptor,receipt:v.type_evidence.receipt})))||m.prior_guard14_public_type_audits.every((v,i)=>v.module===rd.rows[i].module&&E(v.descriptor,rd.rows[i].type_descriptor)&&eqp(v.receipt,rd.rows[i].type_evidence.receipt)));
 const sumPrior=t.core.rows.length+Object.entries(t).filter(([k,v])=>/^prior_guard\d+_passed_modules$/.test(k)).flatMap(([k,v])=>v).reduce((n,v)=>n+v.rows.length,0);
 C("457 exact prior public types",sumPrior===457);
 C("type count total50",t.counts.current_public_types===50&&t.counts.new_source_public_types===40&&t.counts.quarantined_public_types===10&&t.counts.prior_passed_type_reexecutions===0);
 C("held graph one",g.quarantined.length===1&&g.quarantined[0].module===qd.module&&g.quarantined[0].ready===false&&eqp(g.quarantined[0].object,qd.object));
 C("held source excluded",!s.build_order.some(v=>v.source.git_blob===qd.source.git_blob));
 C("held driver consistent",E(m.quarantined_public_type_audit,t.quarantined_driver)&&E(g.quarantined[0].required_type_audit,m.quarantined_public_type_audit)&&E(inf.held_original.fresh_driver,m.quarantined_public_type_audit));
 const qa=parse(x.returnAPI),qp=parse(x.returnPeer),qdriver=qa.public_type_drivers[0],qtext=qdriver.source_text;
 C("held repair source exact",eqp(qa.subjects[0].source,qd.source));
 C("held repair driver exact",eqp(qdriver.source,m.quarantined_public_type_audit.source)&&eqp(H.textPin(qtext),qdriver.source));
 C("held peer closed",qp.status==="CLOSED_UNCHANGED_DRIVER_ONLY");
 C("held driver10 examples8audits",(qtext.match(/^example\b/gm)||[]).length===10&&(qtext.match(/^#print axioms /gm)||[]).length===8);
 C("held labels literal",E([...qtext.matchAll(/^#print axioms .+$/gm)].map(v=>v[0]),m.quarantined_public_type_audit.literal_ordered_audits));
 for(const [i,row] of t.quarantined_module.rows.entries()){const r=qdriver.type_renderings[i];C("held type "+i+" exact full rendering",row.name===r.qualified_name&&row.full_type===r.source_full_type&&row.driver_full_type===r.driver_full_type&&row.complete_type_header===r.source_header);C("held type "+i+" driver example",qtext.includes(row.example));}
 C("held no early admission",qd.currently_usable===false&&qd.proof_source_reentry_allowed===false&&inf.held_original.ready_before_fresh_audit===false&&inf.held_original.ready_only_after_fresh_audit_pass===true);
 C("whole source bundle four",sb.rows.length===4);
 C("exact authority source reviews",E(a.source_reviews,m.source_reviews)&&a.source_reviews.all_selected_source_peers_closed===true&&a.source_reviews.all_current_driver_peers_closed===true);
 for(const [k,w] of Object.entries({controller:x.controller,authority:x.authority,workflow:x.workflow,manifest:x.manifest,selection:x.selection,source_bundle:x.sourceBundle,public_types:x.types,current_dependencies:x.graph,current_parent_selection_overlay:x.overlay}))C("interface exact "+k,eqp(inf[k],w.pin));
 C("interface corrected held output",inf.evidence_contract.held_restoration==="quarantined_guard14_restart/COPY_RECEIPT.json"&&x.heldHelper.raw.includes('"COPY_RECEIPT.json"'));
 C("interface fixed counts",E(inf.counts,m.counts));
 const main=x.main.raw;
 const seq=['quarantine=restore_original_guard14_quarantine(m,imports)','audit=import_type_audit(m["quarantined_public_type_audit"]','check(quarantined_path.read_bytes(),quarantine["object"]','if audit["status"]=="PASS":','ready[quarantine["module"]]','results=[];uninvoked=[];type_results=[audit]','for index,target in enumerate(m["build_order"]):','receipt=invoke_original_guard(target,m["limits"],lean,imports,index)'];
 const positions=seq.map(v=>main.indexOf(v));C("audit-before-ready exact ordering",positions.every((v,i)=>v>=0&&(i===0||v>positions[i-1])));
 C("only fresh proof loop call",(main.match(/invoke_original_guard\(/g)||[]).length===1);
 C("held original proof zero claim",main.includes('"original_proof_recompilations":0')&&main.includes('"quarantined_original_proof_recompilations":0'));
 C("historical qualification additive",main.includes('"historical_qualification_overwritten":False')&&main.includes('save(OUT/"quarantined_guard14_restart"/"AUDIT_QUALIFICATION.json",qualification)'));
 C("failed held object unlinked",main.includes('else:\n        quarantined_path.unlink()'));
 C("fresh generation origin",main.includes('"origin":"ORIGINAL_GUARD15_SOURCE_BUILD"')&&!main.includes('"origin":"ORIGINAL_GUARD14_SOURCE_BUILD"'));
 C("same-object success gate",main.includes('return 0 if qualification["ready"] and len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1'));
 return checks;
}

function checkGuard15Freeze(x,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:Boolean(pass)}),eq=H.equal,pp=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pe=(a,b)=>eq(pp(a),pp(b)),d=JSON.parse(x.inverse.raw);
 C("five fields",d.changed_fields===5);C("not activated",d.activated===false&&d.source_invocations===0&&d.provider_invocations===0&&d.source_changes===0);
 for(const role of ["authority","controller","workflow"]){const row=d[role],before=x[role],after=x["frozen_"+role];C(role+" original full bytes",row.before_text===before.raw);C(role+" frozen full bytes",row.after_text===after.raw);C(role+" original identity",pe(row.before,before.pin)&&pe(H.textPin(row.before_text),row.before));C(role+" frozen identity",pe(row.after,after.pin)&&pe(H.textPin(row.after_text),row.after));}
 const a=JSON.parse(x.authority.raw),fa=JSON.parse(x.frozen_authority.raw),expected=JSON.parse(x.authority.raw);expected.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";expected.execution_authorized=true;
 C("authority exactly two values",eq(expected,fa));C("authority starts disabled",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false);
 const ar=[{before:'"status": "DISABLED_AWAITING_ROOT_FREEZE"',after:'"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'},{before:'"execution_authorized": false',after:'"execution_authorized": true'}];
 for(const [role,replacements] of [["authority",ar],["controller",d.controller.replacements],["workflow",d.workflow.replacements]]){
  C(role+" exact replacement count",replacements.length==={authority:2,controller:2,workflow:1}[role]);let f=x[role].raw,r=x["frozen_"+role].raw;
  for(const [i,e] of replacements.entries()){C(role+" one forward occurrence "+i,f.split(e.before).length===2);f=f.replace(e.before,e.after);}
  for(const [i,e] of [...replacements].reverse().entries()){C(role+" one reverse occurrence "+i,r.split(e.after).length===2);r=r.replace(e.after,e.before);}
  C(role+" exact whole forward",f===x["frozen_"+role].raw);C(role+" exact whole reverse",r===x[role].raw);
 }
 const frozenAuthorityLine='AUTHORITY_PIN='+JSON.stringify(x.frozen_authority.pin),frozenControllerLine='CONTROLLER_PIN='+JSON.stringify(x.frozen_controller.pin);
 C("frozen controller authority binding",x.frozen_controller.raw.split("\n").includes(frozenAuthorityLine));
 C("frozen bootstrap controller binding",x.frozen_workflow.raw.split("\n").some(v=>v.trim()===frozenControllerLine));
 C("frozen manifest pin literal",pe(d.manifest_unchanged,x.manifest.pin));
 C("frozen selection pin literal",pe(d.selection_unchanged,x.selection.pin));
 const block=(text,name,kind="def")=>{const lines=text.split("\n"),i=lines.findIndex(v=>v.startsWith(kind+" "+name+(kind==="def"?"(":"")));if(i<0)throw Error("missing "+name);let j=i+1;for(;j<lines.length;j++){const l=lines[j];if(l.trim()&&/^\S/.test(l)&&!l.startsWith("#"))break;}return lines.slice(i,j).join("\n").trimEnd();};
 const names=[...x.controller.raw.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(v=>v[1]);C("38 function bodies",names.length===38);
 for(const n of names)C("frozen literal function "+n,block(x.controller.raw,n)===block(x.frozen_controller.raw,n));
 C("frozen SafeRedirect literal",block(x.controller.raw,"SafeRedirect","class")===block(x.frozen_controller.raw,"SafeRedirect","class"));
 const inv=JSON.parse(x.workflowInverse.raw);let f=inv.before,r=inv.after;
 for(const [i,e] of inv.edits.entries()){C("workflow generation forward "+i,f.slice(e.before_start_utf16,e.before_start_utf16+e.before.length)===e.before);f=f.slice(0,e.before_start_utf16)+e.after+f.slice(e.before_start_utf16+e.before.length);}
 for(const [i,e] of [...inv.edits].reverse().entries()){C("workflow generation reverse "+i,r.slice(e.after_start_utf16,e.after_start_utf16+e.after.length)===e.after);r=r.slice(0,e.after_start_utf16)+e.before+r.slice(e.after_start_utf16+e.after.length);}
 C("workflow full generation forward",f===inv.after&&f===x.workflow.raw);C("workflow full generation reverse",r===inv.before);
 return checks;
}

function runGuard15IndependentTextReview(input) {
 const H={textPin,equal};
 return [...checkGuard15Structural(input.structural,H), ...checkGuard15Current(input.current,H), ...checkGuard15Freeze(input.freeze,H)];
}

function checkGuard15FinalJoin(x,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:Boolean(pass)}),E=H.equal,pp=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),ep=(a,b)=>!!a&&!!b&&E(pp(a),pp(b)),j=w=>JSON.parse(w.raw),api=j(x.api),idx=j(x.index),map=j(x.map),append=j(x.append),hand=j(x.handoff),m=j(x.manifest),s=j(x.selection),t=j(x.types),qapi=j(x.returnAPI),inf=j(x.interface);
 C("index API",ep(idx.api,x.api.pin));C("index map",ep(idx.map,x.map.pin));C("index interface",ep(idx.interface,x.interface.pin));C("handoff INDEX",ep(hand.index,x.index.pin));C("handoff API",ep(hand.api,x.api.pin));C("handoff map",ep(hand.map,x.map.pin));C("append base map",ep(append.base_map,x.map.pin));
 C("whole disabled controller",api.whole_controller.full_source===x.controller.raw&&ep(api.whole_controller.source,x.controller.pin));
 C("whole disabled workflow",api.whole_workflow.full_source===x.workflow.raw&&ep(api.whole_workflow.source,x.workflow.pin));
 for(const role of ["authority","manifest","selection"]){C("complete API "+role,E(api[role].full,j(x[role]))&&ep(api[role].pin,x[role].pin));}
 for(const role of ["controller","authority","workflow"]){C("API disabled "+role,ep(api.disabled_controls[role],x[role].pin));C("API frozen "+role,ep(api.frozen_controls[role],x["frozen_"+role].pin));C("INDEX frozen "+role,ep(idx.frozen_controls[role],x["frozen_"+role].pin));C("handoff frozen "+role,ep(hand.frozen_controls[role],x["frozen_"+role].pin));}
 C("API frozen inverse",ep(api.frozen_controls.whole_inverse,x.freezeInverse.pin));C("API graph full",E(api.current_graph.full,j(x.graph))&&ep(api.current_graph.pin,x.graph.pin));C("API overlay full",E(api.current_parent_overlay.full,j(x.overlay))&&ep(api.current_parent_overlay.pin,x.overlay.pin));
 C("API all four current type rows",E(api.public_types.current_modules,t.new_modules));C("API held complete types",E(api.public_types.quarantined_module,t.quarantined_module));C("API exact type pin",ep(api.public_types.pin,x.types.pin));C("API type counts",E(api.public_types.counts,t.counts));
 C("API subject count",api.subjects.length===4);
 for(const [i,subject] of api.subjects.entries()){const target=s.build_order[i],got=JSON.parse(JSON.stringify(subject));delete got.full_source;delete got.full_driver;C("API exact target "+i,E(got,target));C("API exact source "+i,H.textPin(subject.full_source).git_blob===target.source.git_blob);C("API exact driver "+i,H.textPin(subject.full_driver).git_blob===target.public_type_audit.source.git_blob);}
 C("API held driver bytes",api.held_audit.full_driver===qapi.public_type_drivers[0].source_text);
 C("API held complete driver descriptor",E(api.held_audit.driver,m.quarantined_public_type_audit));
 C("API held no proof selection",api.held_audit.proof_source_selected===false);
 C("API held complete author packet",ep(api.held_audit.complete_author_api,x.returnAPI.pin));
 C("API count and limits",E(api.counts,m.counts)&&E(api.limits,m.limits));
 C("API source review binding",E(api.source_reviews,m.source_reviews));
 C("two reused restoration peers",api.component_reviews.eight_pass==="34938372093c0929a3723b9f4e3252074995b76b"&&api.component_reviews.held_copy==="faa517a179337477b11e243cf5809b1b8e16f56a");
 C("closed distinct driver peer",api.component_reviews.held_audit==="e0bdb6e48ecab4bc8f196f7da43070b55b098d32");
 C("map93 exact declared paths",map.entries.length===90&&append.entries.length===3&&append.total_paths===93&&append.base_paths===90);
 const entries=map.entries.concat(append.entries),paths=new Set();
 for(const [i,e] of entries.entries()){C("path "+i+" safe unique",e.mode==="100644"&&e.type==="blob"&&!e.path.startsWith("/")&&!e.path.split("/").includes("..")&&!paths.has(e.path));paths.add(e.path);const w=x.leaves[e.sha];C("leaf "+i+" readback identity",!!w&&w.pin.git_blob===e.sha&&w.pin.bytes===e.bytes&&w.pin.sha256===e.sha256);}
 C("ACTIVATE absent",!entries.some(v=>v.path===inf.activation_path)&&append.includes_activation===false);
 const expectedPaths={};expectedPaths[inf.workflow_path]=x.frozen_workflow.pin;expectedPaths[inf.checkpoint_root+"/CONTROLLER.py"]=x.frozen_controller.pin;expectedPaths[inf.checkpoint_root+"/AUTHORITY.json"]=x.frozen_authority.pin;expectedPaths[inf.checkpoint_root+"/MANIFEST.json"]=x.manifest.pin;expectedPaths[inf.checkpoint_root+"/SELECTION.json"]=x.selection.pin;
 for(const [path,pin] of Object.entries(expectedPaths)){const e=entries.find(v=>v.path===path);C("exact stage path "+path,!!e&&e.sha===pin.git_blob&&e.bytes===pin.bytes&&e.sha256===pin.sha256);}
 for(const target of s.build_order){C("mapped exact source "+target.module,entries.some(v=>v.sha===target.source.git_blob));C("mapped exact driver "+target.module,entries.some(v=>v.sha===target.public_type_audit.source.git_blob));}
 C("held corrected driver mapped",entries.some(v=>v.sha===m.quarantined_public_type_audit.source.git_blob));
 C("map inherited custody CP563",map.original14_physical_custody_commit==="29a643afa1de6ad9610d197793d84668a12b1a2b");
 const wr=j(x.workflowPeer);C("distinct bounded workflow closure",wr.status==="CLOSED_UNCHANGED_BOUNDED_SCOPE"&&wr.comparison_count===141&&wr.findings.length===0);
 return checks;
}

function runGuard15FinalIndependentReview(input) {
 return [...runGuard15IndependentTextReview(input), ...checkGuard15FinalJoin(input.final,{textPin,equal})];
}
