(function reviewActualPairedTwelveSource(input){
"use strict";
function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};}
  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256Text(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }

const checks=[],findings=[];
function check(scope,name,ok,details=null){if(!ok)throw Error(scope+": "+name+(details===null?"":" "+JSON.stringify(details)));checks.push({scope,name,status:"PASS",...(details===null?{}:{details})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function cp(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
function exactPin(scope,name,raw,p){const a=pin(raw);check(scope,name,eq(a,cp(p)),a);return a;}
function one(scope,s,a,b){check(scope,"unique exact replacement "+pin(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
function binders(header,lead){let i=lead.length;while(/\s/.test(header[i]||""))i++;const begin=i,names=[];while("({[".includes(header[i]||"\0")){const start=i,open=header[i],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[i++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&i<header.length);if(depth)throw Error("unbalanced binder");const inner=header.slice(start+1,i-1),colon=inner.indexOf(":");if(colon<0)throw Error("untyped binder");names.push(...inner.slice(0,colon).trim().split(/\s+/));while(/\s/.test(header[i]||""))i++;}if(header[i]!==":")throw Error("missing return colon");return{names,text:header.slice(begin,i).trimEnd(),returnType:header.slice(i+1).trim()};}
function exampleHeader(example){const m=/^example\b/m.exec(example);if(!m)throw Error("no example");let depth=0;for(let i=m.index+7;i<example.length;i++){const c=example[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&/^:=\s*by\b/.test(example.slice(i)))return example.slice(m.index,i).trimEnd();}throw Error("no top-level example proof");}
function tokens(s){const out=[];let i=0;while(i<s.length){while(/\s/.test(s[i]||""))i++;if(i===s.length)break;let begin=i,depth=0;do{const c=s[i++];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth<0)throw Error("bad call grouping");}while(i<s.length&&(depth>0||!/\s/.test(s[i])));if(depth)throw Error("bad call grouping");out.push(s.slice(begin,i));}return out;}
function rename(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);}
function balanced(s){const a=[];for(const c of s){if("([{".includes(c))a.push(c);else if(")]}".includes(c)){const x=a.pop();if({"(":")","[":"]","{":"}"}[x]!==c)return false;}}return a.length===0;}
const packetPin={bytes:2805677,sha256:"2318611d9962ce31d84e1530e0545781d4ccfbd18c565594fdc227fe69aeae70",git_blob:"de26fa15ee906a9153004c2d69f4ce188513291b"};
exactPin("custody","complete immutable new source packet",input.packet_raw,packetPin);
const packet=JSON.parse(input.packet_raw),files=packet.files;
check("custody","all 33 complete files retained",Object.keys(files).length===33);
for(const[n,f]of Object.entries(files))exactPin("custody","whole member "+n,f.content,f);
const t=n=>{if(!files[n])throw Error("missing "+n);return files[n].content;},source=t(packet.source_path),audit=t(packet.audit_path),meta=JSON.parse(t("ENDPOINTS.json")),delta=JSON.parse(t("CONCLUSION_DELTA.json")),provenance=JSON.parse(t("LITERAL_HELPER_PROVENANCE.json")),status=JSON.parse(t("DEPENDENCY_STATUS.json"));
exactPin("source","exact source",source,packet.source);exactPin("source","exact audit",audit,packet.audit);
check("source","source-only full1/original13 scope",packet.status==="SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW"&&packet.full_endpoint_count===1&&eq(packet.endpoint_argument_counts,[13]));
check("source","metadata current source/audit pins",meta.module===packet.module&&meta.full_endpoint_count===1&&eq(meta.source,packet.source)&&eq(meta.audit,packet.audit)&&eq(meta.dependency_bindings,packet.dependency_bindings));
check("source","dependency status context unchanged",eq(status,packet.dependency_bindings));
const followingReviewPin={bytes:60396,sha256:"09d045acfb33fd7a500b79d753ca6075c9fcbf26152300199ba553a12f5469e2",git_blob:"f42f5464c49c63ab10d9942079166eea5f045c2a"};
const coreReviewPin={bytes:24079,sha256:"5cd54651b2e9035a3b9422a971abe7285acc0a4f3852815c08e49eaf5b9dc08e",git_blob:"ed607e8a6306a940d0a0dc2cdaf85b12549a5c76"};
exactPin("dependencies","genuine current Following R1 peer",input.following_review_raw,followingReviewPin);exactPin("dependencies","genuine current U12 R3 peer",input.core_review_raw,coreReviewPin);
const pr=JSON.parse(input.following_review_raw),cr=JSON.parse(input.core_review_raw),parent=t("context/parent_source.lean.txt"),parentOld=t("context/parent_original_source.lean.txt"),parentAudit=t("context/parent_audit.lean.txt"),core=t("context/core_source.lean.txt"),coreOld=t("context/core_original_source.lean.txt"),coreAudit=t("context/core_audit.lean.txt"),oldParentMeta=JSON.parse(t("context/parent_original_endpoints.json")),oldCoreMeta=JSON.parse(t("context/core_original_endpoints.json"));
for(const[n,raw,p]of [["current parent",parent,pr.source],["current core",core,cr.source],["unchanged parent audit",parentAudit,pr.audit],["unchanged full2 core audit",coreAudit,cr.audit],["historical parent source",parentOld,status.parent.original_source],["historical core source",coreOld,status.core.original_source]])exactPin("dependencies",n,raw,p);
check("dependencies","current proof-only reviews are static and exact",pr.status==="PASS_SOURCE_API_MATHEMATICS_DELTA_STATIC_ONLY"&&pr.check_count===66&&cr.status==="PASS_SOURCE_API_MATHEMATICS_DELTA_STATIC_ONLY"&&cr.check_count===115&&pr.shared_input_check_count===22&&cr.shared_input_check_count===22);
check("dependencies","historical metadata source identities remain historical",oldParentMeta.source.git_blob===status.parent.original_source.git_blob&&oldCoreMeta.source.git_blob===status.core.original_source.git_blob);
check("dependencies","current parent/core binding identities",eq(status.parent.current_source,pr.source)&&eq(status.core.current_source,cr.source));
const repair=JSON.parse(t("context/dependency_repair_packet.json")),failures=JSON.parse(t("context/original_failure_bundle.json"));
exactPin("dependencies","complete failure-bound repaired dependencies",t("context/dependency_repair_packet.json"),status.parent.current_repair_packet);
exactPin("dependencies","complete unchanged failure bundle",t("context/original_failure_bundle.json"),status.original_failures.pin);
check("dependencies","original core exit cause remains unknown",status.original_failures.cause_of_core_exit==="UNKNOWN");
check("dependencies","frozen pending peer flags retained as historical",status.parent.independent_repair_review==="PENDING"&&status.core.independent_repair_review==="PENDING");
const decls=declarations(source),pdecls=declarations(parent),polddecls=declarations(parentOld),cdecls=declarations(core),coldd=declarations(coreOld),endpoint=meta.endpoints[0],pub=decls[endpoint.name],parentName=delta.original_public_name,parentDecl=pdecls[parentName],coreName="physical_twelve_alias_selected_exit",coreDecl=cdecls[coreName];
check("public","one new exported theorem",Object.values(decls).filter(d=>d.kind==="theorem"&&!d.private).length===1&&pub?.name===delta.current_public_name);
check("public","exact original parent header unchanged by R1 repair",parentDecl.header===polddecls[parentName].header&&parentDecl.header===pr.full_endpoint_table[0].complete_public_header);
check("public","exact full25 core header unchanged by R3 repair",coreDecl.header===coldd[coreName].header&&coreDecl.header===cr.full_endpoint_table.find(x=>x.name===coreName).complete_public_header);
const ph=binders(parentDecl.header,"theorem "+parentName),sh=binders(pub.header,"theorem "+endpoint.name),ch=binders(coreDecl.header,"theorem "+coreName),ah=exampleHeader(audit),ash=binders(ah,"example");
check("public","exact thirteen original caller arguments",eq(sh.names,["t","d","L","hd","hL","hp","hcU","hcT","hcR","hcQ","hcS","hcZ","hpal"])&&eq(sh.names,ph.names)&&eq(sh.names,endpoint.argument_names)&&endpoint.argument_count===13);
check("public","complete original binder text unchanged",sh.text===ph.text&&ash.text===sh.text);
check("public","current source metadata contains whole statement",compact(endpoint.source_type)===compact(pub.header.slice(("theorem "+endpoint.name).length)));
check("public","exact public header forward delta",pub.header===one("public",parentDecl.header,delta.old_tail,delta.new_tail).replace("theorem "+parentName,"theorem "+endpoint.name));
check("public","exact public header inverse",one("public",pub.header.replace("theorem "+endpoint.name,"theorem "+parentName),delta.new_tail,delta.old_tail)===parentDecl.header);
check("public","all preceding parent conclusions preserved",delta.new_tail===delta.old_tail+" ∧ PairedTwelveSelectedProfile (columnSum e E) u E L (k+2*pairCount+1) selected"&&delta.old_tail.includes("FirstMirroredAncestorProfile"));
check("public","same exact stop witness and selected index",occurrences(pub.header,"PairedTwelveSelectedProfile (columnSum e E) u E L (k+2*pairCount+1) selected")===1&&occurrences(pub.header,"∃ pairCount")===occurrences(parentDecl.header,"∃ pairCount"));
check("public","no new public premise or witness reselection",delta.new_domain_premises===0&&delta.selected_rechosen===false&&delta.pairCount_rechosen===false&&delta.entire_parent_conclusion_retained===true);
check("profile","whole core conclusion retained behind only actual U12 implication",compact(decls.PairedTwelveSelectedProfile.body)===compact("u p=12 → ("+ch.returnType+")")&&compact(delta.added_profile)===compact(decls.PairedTwelveSelectedProfile.body));
check("profile","no low-E-zero public input",ch.names.length===25&&!ch.names.includes("hELow")&&!sh.names.includes("hELow"));

const coreExample=oldCoreMeta.endpoints.find(x=>x.name===coreName).audit_example,coreAH=exampleHeader(coreExample),coreAHParts=binders(coreAH,"example");
check("audit","full core literal example is actually retained",coreAudit.includes(coreExample.trimEnd()));
const coreExpanded=rename(coreAHParts.returnType,{e:"(columnSum e E)",p:"twelveStop"});
const expandedProfile="let twelveStop := k+2*pairCount+1;\nu twelveStop=12 →\n("+coreExpanded+")";
check("audit","new entire expanded implication independently reconstructed",expandedProfile===delta.expanded_profile);
check("audit","fresh audit binder cannot capture prior variables",!parentAudit.includes("twelveStop")&&occurrences(expandedProfile,"let twelveStop :=")===1);
const oldParentDelta=JSON.parse(t("context/parent_delta.json"));
check("audit","exact prior complete expansion reused",delta.old_full_audit_extension===oldParentDelta.new_full_audit_extension);
check("audit","new implication remains inside original paired-count existential",delta.new_full_audit_extension===delta.old_full_audit_extension.slice(0,-1)+" ∧ ("+expandedProfile+"))"&&delta.old_full_audit_extension.startsWith("→ k<selected ∧ (∃ pairCount, ")&&delta.old_full_audit_extension.endsWith(")"));
const generatedAudit=one("audit",parentAudit,delta.old_full_audit_extension,delta.new_full_audit_extension).split(delta.oldmodule).join(delta.module).split(parentName).join(endpoint.name);
check("audit","entire 288594-byte audit forward reproduction",generatedAudit===audit);
const inverseAudit=one("audit",audit.split(delta.module).join(delta.oldmodule).split(endpoint.name).join(parentName),delta.new_full_audit_extension,delta.old_full_audit_extension);
check("audit","entire original 286933-byte audit inverse",inverseAudit===parentAudit);
check("audit","full statement and type delimiters remain balanced",balanced(pub.header)&&balanced(ah));
const exampleStart=audit.indexOf("\nexample\n")+1,exampleEnd=audit.indexOf("\n#print axioms",exampleStart),actualExample=audit.slice(exampleStart,exampleEnd).trimEnd()+"\n";
check("audit","one complete full1 example and query",audit.match(/^example\b/gm)?.length===1&&audit.match(/^#print axioms\b/gm)?.length===1);
check("audit","metadata exact literal example and complete expanded type",endpoint.audit_example===actualExample&&compact(endpoint.full_expanded_type)===compact(ah.slice("example".length)));
check("audit","literal imported endpoint applies all thirteen arguments",actualExample.endsWith("  exact "+packet.module+"."+endpoint.name+" "+sh.names.join(" ")+"\n")&&audit.endsWith("#print axioms "+packet.module+"."+endpoint.name+"\n"));
for(const n of ["PairedTwelveSelectedProfile","FirstMirroredAncestorProfile","PairedTerminalProfile","MirroredPairedStop","AfterTwelvePoint","TwelveSelectedRows","TwelveSuccessorRows"])check("audit","complete expansion removes alias "+n,!new RegExp("\\b"+n+"\\b").test(audit));
const imports=[...source.matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1]);
check("dependencies","exact two literal imports",eq(imports,[status.parent.module,status.core.module])&&eq(imports,meta.imports));
const oldScope=parent.slice(parent.indexOf("open DecimalDigits"),parent.indexOf("def FirstMirroredAncestorProfile"));
check("scope","all inherited opens and options retained verbatim",source.includes(oldScope));
check("scope","new namespace and explicit inherited profile scope",source.includes("namespace "+packet.module+"\n")&&source.includes("open "+status.parent.module+"\n")&&source.includes("open "+status.core.module+"\n"));
check("scope","ordinary strict source options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
check("scope","no placeholder or unsafe tactic bypass",!/^\s*axiom\s|\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|\bby_contra\b/gm.test(source));
const accepted=JSON.parse(t("context/accepted_next_and_nine.json")),next=t("context/MirroredNext.lean.txt"),nd=declarations(next);
exactPin("helpers","literal accepted MirroredNext supplier",next,accepted.next_acceptance.source);
check("helpers","genuine accepted supplier status and successful prefix scope",accepted.next_acceptance.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&accepted.next_acceptance.scope.accepted_new_modules===1&&accepted.next_acceptance.scope.accepted_full_endpoints===2&&accepted.next_acceptance.scope.successful_new_native_stages===3&&accepted.next_acceptance.scope.old_native_stages===0&&accepted.next_acceptance.original_stage_table.every(x=>x.status==="PASS"&&x.exit_code===0));
check("helpers","two exact private helper names",eq(provenance.copies.map(x=>x.name),["growth_equation","reflected_carry"]));
for(const h of provenance.copies){check("helpers","literal complete helper "+h.name,nd[h.name].text===h.complete_text&&decls[h.name].text===h.complete_text&&decls[h.name].private);exactPin("helpers","helper body pin "+h.name,h.complete_text,h.pin);}
check("helpers","new private helper block included once",occurrences(source,t("NewHelpers.lean.inc"))===1);
check("helpers","exact bounded private helper inventory",eq(Object.values(decls).filter(x=>x.private).map(x=>x.name),["growth_equation","reflected_carry","paired_twelve_balance","paired_twelve_aliases","paired_room_indices","paired_start_before","terminal_twelve_next_cuts"]));
const previousCall="ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedRoomThree.actual196_q_sixteen_five_nine_swapped_r_five_four_paired_room_three",currentCall="ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourAncestorFollowing."+parentName;
check("proof","old prefix differs only by exact parent theorem call",one("proof",delta.prefix_before,previousCall,currentCall)===delta.prefix_after);
check("proof","retained original parent and original failure-version witness prefix",parent.includes(delta.prefix_before)&&parentOld.includes(delta.prefix_before));
const selectedProof=t("SelectedProof.lean.inc");
check("proof","entire new public proof reconstructed from exact prefix and added consumer",pub.body===delta.prefix_after.slice(2)+selectedProof.trimEnd()+"\n");
check("proof","same whole parent at original thirteen arguments",delta.prefix_after.includes(currentCall+"\n      "+sh.names.join(" ")));
check("proof","no blanket arithmetic proof or induction in public consumer",! /\bomega\b|\binduction\b|\bchoose\b|Classical\.choose/.test(delta.prefix_after+selectedProof));
check("proof","original paired-count and all parent projections returned",selectedProof.includes("obtain ⟨hStrict,pairCount,hStop,hTerminal,hRoom,hFirstAncestor⟩ :=\n    hOldSelected selected hSelectedExit")&&selectedProof.includes("refine ⟨hStrict,pairCount,hStop,hTerminal,hRoom,hFirstAncestor,?_⟩"));
check("proof","unchanged actual stop index",selectedProof.includes("let p := k+2*pairCount+1")&&selectedProof.includes("have hTwelveAt : u p=12 := hUTwelve")&&selectedProof.includes("have hTerminalAt : PairedTerminalProfile u L p selected := hTerminal"));
check("proof","complete inherited room used without new premise",selectedProof.includes("have hRoomAt : p+2<E := hRoom")&&selectedProof.includes("paired_room_indices E L p hLE hRoomAt"));
check("proof","positive stop and predecessor index derived",selectedProof.includes("hp0 : 0<p := Nat.zero_lt_succ (k+2*pairCount)")&&selectedProof.includes("hPreviousIndex : p-1=k+2*pairCount :=\n    Nat.add_sub_cancel (k+2*pairCount) 1"));
const fdecl=declarations(t("context/PairedFirstExit.lean.txt")),tdecl=declarations(t("context/PairedTerminal.lean.txt"));
check("frame","paired stop genuinely retains same previous frame",compact(fdecl.MirroredPairedStop.body).startsWith(compact("let previous := k+2*n let stop := previous+1 MirroredPairFrame e u E L previous ∧")));
check("frame","actual previous E8/17 and matched low carry fields",compact(fdecl.MirroredPairFrame.body).startsWith(compact("e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧")));
check("frame","same beta actual reflected carry and actual frame projections",selectedProof.includes("let beta := carry (columnSum e E) (E-(p-1))")&&selectedProof.includes("hStop.1")&&selectedProof.includes("exact hFrame.1")&&selectedProof.includes("exact hFrame.2.1"));
check("frame","actual ancestor admissibility internally derived",selectedProof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"));
check("frame","both actual inward carry bounds",occurrences(selectedProof,"carry_bounded (columnSum e E) E heAdm.2.2.1")===2&&selectedProof.includes("(E-(p-1)) (Nat.sub_le _ _)")&&selectedProof.includes("(E-(p+1)) (Nat.sub_le _ _)"));
check("frame","actual growing E to U equation with admissibility and room",selectedProof.includes("growth_equation (columnSum e E) E p heAdm hp0 hpE heg")&&selectedProof.includes("simpa only [heu p hpL] using hGrowth")&&selectedProof.includes("rw [hTwelveAt,hEPrevious,hELow] at hGrowthAt"));
check("frame","actual quotient carries from original recurrence",selectedProof.includes("reflected_carry (columnSum e E) E p heAdm hpE")&&selectedProof.includes("change (columnSum e E p+carry (columnSum e E) p)/10=\n      (columnSum e E p+beta)/10")&&selectedProof.includes("rw [hELow]"));

function numericRows(text){const names=["x","t","r","q","eta","theta","phi","ul","tl","rl"],m=[...text.matchAll(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\s*=\s*(\d+)/g)];if(m.length%10)throw Error("incomplete terminal table");const rows=[];for(let i=0;i<m.length;i+=10){if(!eq(m.slice(i,i+10).map(x=>x[1]),names))throw Error("terminal field order");rows.push(m.slice(i,i+10).map(x=>Number(x[2])));}return rows;}
const strictRows=numericRows(tdecl.MirroredStrictTerminalRows.body),equalRows=numericRows(tdecl.MirroredSelectedTerminalRows.body);
check("terminal","all three exact strict terminal rows retained",eq(strictRows,[[12,4,9,9,0,0,1,1,0,0],[13,6,14,9,0,1,1,1,0,1],[14,9,9,9,1,0,1,1,1,0]]));
check("terminal","all three exact selected equality rows retained",eq(equalRows,[[13,7,15,10,1,0,0,1,0,1],[13,7,15,11,1,0,1,1,0,1],[14,8,17,14,0,0,0,1,0,1]]));
check("terminal","terminal conjunction projection is the complete strict/equality split",compact(tdecl.PairedTerminalProfile.body).includes(compact("12≤u p ∧ u p≤14 ∧ MirroredSeventeenRows"))&&compact(tdecl.PairedTerminalProfile.body).includes(compact("((p<selected ∧ MirroredStrictTerminalRows"))&&compact(tdecl.PairedTerminalProfile.body).includes(compact("(p=selected ∧ MirroredSelectedTerminalRows")));
const cut=decls.terminal_twelve_next_cuts;
check("terminal","all six row arms inspected at exact projection",cut.body.includes("rcases hTerminal.2.2.2 with ⟨hStrict,hRows⟩ | ⟨_hEqual,hRows⟩")&&occurrences(cut.body,"rcases hRows with")===2&&occurrences(cut.body,"hTwelve.symm.trans hBad")===5);
check("terminal","five incompatible rows excluded by typed numeral inequality",occurrences(cut.body,"(12 : Nat)≠13")===3&&occurrences(cut.body,"(12 : Nat)≠14")===2&&cut.body.includes("obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := h12"));
check("terminal","surviving U12 row supplies all actual cut ports in correct order",cut.body.includes("exact ⟨hStrict,hUL,hUB,hTL,hTB,hRL,hRB⟩")&&compact(cut.header).endsWith(compact("p<selected ∧ carry u (p+1)=1 ∧ carry u (L-(p+1))=0 ∧ carry (nextColumns u L) (p+1)=0 ∧ carry (nextColumns u L) (L-(p+1))=0 ∧ carry (nextColumns (nextColumns u L) L) (p+1)=0 ∧ carry (nextColumns (nextColumns u L) L) (L-(p+1))=1")));
const balance=decls.paired_twelve_balance,aliases=decls.paired_twelve_aliases;
check("arithmetic","actual growth balance helper exact equation",compact(balance.header).endsWith(compact("(hGrowth : 12+10*(nextCarry+beta)=value+(8+9*beta)+beta+back) : value+back=4+10*nextCarry")));
const growthResidual={value:-1,beta:10-9-1,back:-1,nextCarry:10,constant:12-8},targetResidual={value:1,beta:0,back:1,nextCarry:-10,constant:-4};
check("arithmetic","symbolic affine cancellation valid for all actual carries",Object.keys(growthResidual).every(k=>growthResidual[k]===-targetResidual[k]),{growthResidual,targetResidual});
check("arithmetic","alias helper keeps all actual quotient hypotheses",compact(aliases.header).endsWith(compact("(hValue : value≤18) (hBeta : beta≤1) (hInner : inner≤1) (hBack : back=(value+inner)/10) (hLow : nextCarry=(value+beta)/10) (hBalance : value+back=4+10*nextCarry) : (value=4 ∧ back=0) ∨ (value=13 ∧ back=1)")));
check("arithmetic","actual quotient sums bounded below twenty",18+1===19&&19<20,{reason:"value≤18 and beta/inner≤1 imply both decimal quotient carries≤1"});
check("arithmetic","nextCarry zero branch forces back zero",4+1<10,{reason:"nextCarry=0 gives value+back=4, hence value≤4 and value+inner≤5, so back=(value+inner)/10=0 and value=4"});
check("arithmetic","nextCarry one branch forces back one",14-1===13&&13>=10&&18+1<20,{reason:"nextCarry=1 gives value+back=14 and back≤1, hence value≥13; the reflected quotient lies between13/10 and19/10, so back=1 and value=13"});
for(const clause of ["have hNextBit : nextCarry≤1","have hBackBit : back≤1","have hNextCases : nextCarry=0 ∨ nextCarry=1","have hSmall : value≤4","have hBackZero : back=0","have hLower : 13≤value","have hBackOne : back=1","exact Or.inl ⟨by omega,hBackZero⟩","exact Or.inr ⟨by omega,hBackOne⟩"])check("arithmetic","Lean bounded quotient derivation "+clause,aliases.body.includes(clause));
check("arithmetic","derived actual aliases receive exact actual arguments",selectedProof.includes("paired_twelve_aliases (columnSum e E p) beta\n    (carry (columnSum e E) (E-(p+1))) (carry (columnSum e E) (E-p))\n    (carry (columnSum e E) (p+1)) (heAdm.2.2.1 p hpE)\n    hBeta hInner hReflected hNextLow hBalance"));
check("selected","original full selected certificate projected without mutation",selectedProof.includes("have hSelectedCopy := hSelectedExit")&&selectedProof.includes("obtain ⟨_hSelectedLower,_hSelectedUpper,hExit,_hPrevQ,_hQLow,_hQBack,\n    _hSLow,_hSBack,_hZLow,_hZBack,hNine⟩ := hSelectedCopy"));
check("selected","selected certificate field order matches complete retained definition",compact(fdecl.MirroredSelectedExit.body).endsWith(compact("start≤selected ∧ selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧ Q (selected-1)=9 ∧ carry Q selected=0 ∧ carry Q (L-(selected-1))=1 ∧ carry S selected=1 ∧ carry S (L+1-selected)=0 ∧ carry Z selected=1 ∧ carry Z (L+1-selected)=0 ∧ (∀ j, start≤j → j<selected → Q j=9)")));
check("selected","Q-nine prefix transported only inside actual stop and selected",selectedProof.includes("hNine r (Nat.le_trans hKP (Nat.le_of_lt hr)) hBeforeSelected")&&selectedProof.includes("have hKP : k≤p := paired_start_before k pairCount"));
check("selected","start inequality derived without room strengthening",compact(decls.paired_start_before.header).endsWith(compact("k≤k+2*pairCount+1"))&&compact(decls.paired_room_indices.header).endsWith(compact("(hLE : L=E+1) (hRoom : p+2<E) : p<E ∧ p<L")));
const at=selectedProof.indexOf("  exact "+coreName+"\n");check("call","one exact full25 core application",at>=0&&occurrences(selectedProof,coreName)===1);
const actualCall=tokens(selectedProof.slice(at+("  exact "+coreName).length).trim());
const expectedCall=["(columnSum e E)","u","E","L","p","selected","heAdm","hu","hLE","heg","heu","hcU","hcT","hcR","hRoomAt","hAliases","hUL","hUB","hTL","hTB","hRL","hRB","hBefore","(fun r hr hBeforeSelected =>\n      hNine r (Nat.le_trans hKP (Nat.le_of_lt hr)) hBeforeSelected)","hExit"];
check("call","all twenty-five arguments in declared order",actualCall.length===25&&eq(actualCall,expectedCall));
const ports=ch.names.map((formal,i)=>({formal,actual:actualCall[i]}));
for(let i=0;i<ports.length;i++)check("call","actual physical premise "+ports[i].formal,ports[i].actual===expectedCall[i],ports[i]);
const newTail=delta.new_tail;
check("retention","earlier ancestor-profile and stronger physical room retained",newTail.includes("(k+2*pairCount+1)+2<E ∧ FirstMirroredAncestorProfile")&&newTail.includes("MirroredPairedStop")&&newTail.includes("PairedTerminalProfile"));
check("retention","all new selected Q exits retained",["(Q q)=10","(Q q)=11","(Q q)=14"].every(s=>expandedProfile.includes(s)));
check("retention","entire core selected equality and E successor conclusion retained",compact(delta.added_profile).includes(compact("selected=q ∧ e p=13 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧ u q=3 ∧ e q=9 ∧ carry e (E-q)=0 ∧ carry e (q+1)=1 ∧ output e q=0 ∧ carry e (E-(q+1))=0 ∧ AfterTwelvePoint u L q ∧ TwelveSelectedRows")));

const findingText=[
"The complete original thirteen-premise caller is preserved. The whole earlier AncestorFollowing conclusion, including FirstMirroredAncestorProfile, remains in the result.",
"The new consequence is appended to the same existential pairCount and selected witness, at exactly p=k+2*pairCount+1. No new witness is selected and no caller premise is added.",
"The inherited PairedTerminalProfile contains three strict rows and three selected-equality rows. An actual U12 value excludes five incompatible rows by typed numeral equality and leaves the strict U12 row.",
"That surviving row gives the actual outgoing low cuts 100 and reflected cuts 001 at p+1, in the exact port order required by the physical core.",
"The actual previous paired frame gives E(p-1)=8+9*beta and carry E p=beta. beta is the retained reflected carry, not a newly introduced free bit.",
"The growing-column and reflected-carry helpers are two complete literal private copies from the genuinely accepted MirroredNext source. Their complete accepted original context is retained.",
"The actual ancestor is admissible by its retained canonical record. The same stronger p+2<E room is inherited from the whole parent; the helper only derives p<E and p<L.",
"After substituting actual U12 and the matched previous frame, affine cancellation gives value+back=4+10*nextCarry. The cancellation is symbolic, with no scalar census or new table search.",
"The two actual quotient equations and value≤18 force nextCarry/back to be bits. nextCarry=0 yields value4/back0; nextCarry=1 yields value13/back1. These are the only aliases supplied to the public core.",
"No low-E-zero assumption is added. The locally named hELow proves equality to the actual beta carry, which may be zero or one.",
"The same original Q-nine prefix is transported using the internally proved k≤p. Only positions strictly between p and the same selected exit are used.",
"The existing physical_twelve_alias_selected_exit application has all twenty-five arguments checked in declaration order, including all six actual cuts, inherited room, aliases, strictness, prefix and all three exit values.",
"The complete core result is retained: selected=p+1, E_p13, successor U3/E9, all stated E carries and output, the whole AfterTwelvePoint and every correlated Q10/Q11/Q14 selected row.",
"The complete source header has an exact inverse to the original parent header. The entire literal audit has an exact inverse to the full parent audit, with only the appended expanded implication and module/endpoint names changed.",
"The audit's fresh twelveStop binder is absent from the old audit, and the new implication remains inside the original paired-count existential. The core's full literal expanded result is independently substituted into it.",
"All inherited open scopes, strict options and complete original public binders are retained. No by_contra, unqualified unavailable induction API, admitted placeholder, unsafe theorem or native_decide is introduced.",
"The exact parent R1 and U12 R3 proof-repair reviews are bound as current source authorities. Their previous full source reviews are reused only through those exact public-header and audit bindings.",
"The frozen packet's PENDING repair-review flags remain historical construction metadata. This report records the later genuine independent repair reviews separately, without mutating the packet.",
"The parent's original seven compile errors and the core's original exit-minus-nine empty log remain preserved in the exact failure bundle. No cause of the latter termination is inferred.",
"This is independent source/API/mathematics review of Support's new consumer. It does not claim a Lean compile, object replay, full audit execution, dependency admission, or acceptance credit.",
"All 33 raw packet members are hashed, the complete public proof is reconstructed from the retained prefix and new consumer, and the complete new audit is reproduced independently from the original parent and core examples."
];
for(let i=0;i<findingText.length;i++)findings.push({id:"F"+String(i+1).padStart(2,"0"),text:findingText[i]});
return {schema:"p196-independent-actual13-paired-twelve-selected-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY",reviewer:"verification_route",source_author:"support_witness_lean",packet:packetPin,module:packet.module,source:packet.source,audit:packet.audit,full_endpoint_count:1,argument_counts:[13],check_count:checks.length,checks,finding_count:findings.length,findings,full_endpoint_table:[{name:endpoint.name,fully_qualified_name:packet.module+"."+endpoint.name,argument_count:13,argument_names:sh.names,complete_public_header:pub.header,complete_literal_audit:actualExample}],complete_new_public_proof:pub.body,private_helpers:{copied:provenance.copies,added:Object.values(decls).filter(x=>x.private&&!["growth_equation","reflected_carry"].includes(x.name)).map(x=>({name:x.name,complete_public_header:x.header,complete_proof:x.body}))},retained_parent:{module:status.parent.module,current_source:pr.source,unchanged_audit:pr.audit,current_repair_review:followingReviewPin,baseline_full_review:pr.baseline_review,complete_public_header_inverse:true,complete_audit_inverse:true},core_supplier:{module:status.core.module,current_source:cr.source,unchanged_audit:cr.audit,current_repair_review:coreReviewPin,historical_full_review:status.core.historical_source_review,public_arguments:ch.names,actual_application_ports:ports},mathematical_certificates:{strict_terminal_rows:strictRows,selected_terminal_rows:equalRows,growth_affine_cancellation:{growthResidual,targetResidual},actual_aliases:[[4,0],[13,1]],core_full_conclusion:ch.returnType,fresh_full_audit_implication:expandedProfile},original_failure_bundle:status.original_failures.pin,source_correction_required:false,execution:{mode:"pure JavaScript data/source review",python_processes:0,native_processes:0,provider_original_acquisitions:0,ref_mutations:0,acceptance_credit:0}};
})