(()=>{
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

  function leanMask(raw){
    let out="",mode="",depth=0;
    for(let i=0;i<raw.length;i++){
      const c=raw[i],d=raw[i+1];
      if(mode==="line"){out+=c==="\n"?"\n":" ";if(c==="\n")mode="";continue;}
      if(mode==="str"){if(c==="\\"){out+=" ";if(i+1<raw.length){i++;out+=raw[i]==="\n"?"\n":" ";}}else{out+=c==="\n"?"\n":" ";if(c==='"')mode="";}continue;}
      if(depth){if(c==="/"&&d==="-"){out+="  ";i++;depth++;}else if(c==="-"&&d==="/"){out+="  ";i++;depth--;}else out+=c==="\n"?"\n":" ";continue;}
      if(c==="-"&&d==="-"){mode="line";out+="  ";i++;}
      else if(c==="/"&&d==="-"){depth=1;out+="  ";i++;}
      else if(c==='"'){mode="str";out+=" ";}
      else out+=c;
    }
    if(depth||mode==="str")throw Error("Unclosed Lean lexical mask");
    return out;
  }
  const allLeanDeclarations=new Map();
  function leanAudits(raw,module){
    const ls=leanMask(raw).split("\n"),stack=[],decl=new Map(),printed=[];let ns="";
    for(const l of ls){
      let t=l.match(/^\s*namespace\s+(\S+)\s*$/);
      if(t){stack.push(ns);ns=t[1].startsWith("_root_.")?t[1].slice(7):(ns?ns+".":"")+t[1];continue;}
      if(/^\s*section(?:\s+\S+)?\s*$/.test(l)){stack.push(ns);continue;}
      if(/^\s*end(?:\s+\S+)?\s*$/.test(l)){if(!stack.length)throw Error("Unmatched end "+module);ns=stack.pop();continue;}
      t=l.match(/^\s*(?:@\[[^\n]*\]\s*)?((?:(?:private|protected|noncomputable)\s+)*)(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/);
      if(t)decl.set((ns?ns+".":"")+t[2],/\bprivate\b/.test(t[1]));
      t=l.match(/^\s*#print axioms\s+(\S+)\s*$/);
      if(t)printed.push({literal:t[1],ns});
    }
    if(stack.length)throw Error("Unclosed scope "+module);
    for(const [name,isPrivate] of decl)allLeanDeclarations.set(name,isPrivate);
    return printed.map(p=>{
      let ns=p.ns,candidates=[];while(ns){candidates.push(ns+"."+p.literal);ns=ns.includes(".")?ns.slice(0,ns.lastIndexOf(".")):"";}
      candidates.push(p.literal.replace(/^_root_\./,""));const found=candidates.find(x=>allLeanDeclarations.has(x));
      if(!found)throw Error("Audit declaration unresolved "+module+" "+p.literal);
      return allLeanDeclarations.get(found)?"_private."+module+".0."+found:found;
    });
  }
  function topToken(raw,token){
    const masked=leanMask(raw);let d=0;
    for(let i=0;i<masked.length;i++){
      if(!d&&masked.startsWith(token,i))return i;
      if("({[".includes(masked[i]))d++;else if(")}]".includes(masked[i]))d--;
    }return -1;
  }
  function header(raw,row){
    let chunk=raw.slice(row.source_start_utf16);
    let ends=[topToken(chunk,":="),topToken(chunk," where"),topToken(chunk,"\n  |")].filter(x=>x>=0);
    if(!ends.length)throw Error("Missing declaration delimiter "+row.name);
    return chunk.slice(0,Math.min(...ends)).trimEnd().replace(/^@\[[^\n]*\]\s*/,"");
  }
  function expectedExample(full,row){
    if(row.name==="P196.OriginalArithmeticGuard.Word")return "example : Type := @"+row.name;
    let tail=full.replace(/^(?:(?:noncomputable|protected)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+[^\s(:{]+\s*/,"");
    let p=topToken(tail,":");if(p<0)throw Error("Missing result type "+row.name);
    let bs=tail.slice(0,p).trim(),res=tail.slice(p+1).trim();
    return "example : "+(bs?"∀ "+bs+", ":"")+res+" := @"+row.name;
  }

function checkNfa(P,H,L){
 const r=[],eq=H.equal,ck=(name,ok)=>r.push({name,pass:!!ok}),raw=k=>P.items[k].raw,pin=k=>P.items[k].pin,doc=k=>JSON.parse(raw(k));
 for(const [k,v] of Object.entries(P.items))ck("Whole input identity "+k,eq(H.textPin(v.raw),v.pin));
 const I=doc("guard5_nfa_driver_inverse"),A=doc("guard5_nfa_driver_api");
 ck("NFA old/current identities",eq(H.textPin(I.complete_before),I.original)&&eq(H.textPin(I.complete_after),I.current));
 ck("NFA current body",I.complete_after===raw("guard5_nfa_driver_current"));
 ck("NFA exact two changes",I.sequential_operations.length===2);
 let f=I.complete_before;for(const [i,o] of I.sequential_operations.entries()){
  if(o.kind==="replace_once"){ck("NFA unique replace "+i,f.split(o.before).length===2);f=f.replace(o.before,o.after);}
  else{ck("NFA append",o.kind==="append"&&o.before==="");f+=o.after;}}
 ck("NFA full forward equality",f===I.complete_after);
 let rev=I.complete_after;for(const o of [...I.sequential_operations].reverse()){
  if(o.kind==="append"){ck("NFA reverse suffix",rev.endsWith(o.after));rev=rev.slice(0,-o.after.length);}
  else{ck("NFA reverse unique",rev.split(o.after).length===2);rev=rev.replace(o.after,o.before);}}
 ck("NFA full reverse equality",rev===I.complete_before);
 const removed=I.complete_after.replace("\nnoncomputable section\n\n","\n").slice(0,-5);
 ck("NFA only one opening and closing section",removed===I.complete_before&&I.complete_after.split("noncomputable section").length===2);
 const ex=s=>[...L.leanMask(s).matchAll(/^example\b[\s\S]*?:=\s*@[A-Za-z0-9_.]+/gm)].map(m=>s.slice(m.index,m.index+m[0].length).trim());
 const b=ex(I.complete_before),a=ex(I.complete_after),audit=s=>[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
 ck("NFA twenty-seven complete examples",a.length===27&&b.length===27&&P.nfa_types.rows.length===27);
 P.nfa_types.rows.forEach((x,i)=>{
  ck("NFA example retained "+x.name,a[i]===b[i]);
  ck("NFA exact type expression "+x.name,a[i]===x.example.trim());
  ck("NFA exact original proof header "+x.name,L.header(P.nfa_source.raw,x)===x.full_type);
  ck("NFA API retained contract "+x.name,eq(A.public_type_contracts[i],x));
 });
 const old=P.prior_drivers.find(x=>x.module==="P196OriginalGuardAudit.ForwardFiniteNFA");
 ck("NFA seven ordered audits",audit(I.complete_after).length===7&&eq(audit(I.complete_before),audit(I.complete_after))&&eq(audit(I.complete_after),old.audits));
 ck("NFA original driver selection",eq(old.source,I.original));
 ck("NFA descriptor current driver",eq(A.descriptor,{...old,source:I.current}));
 for(const prefix of ["import ","set_option ","namespace ","open "])
  ck("NFA unchanged "+prefix,eq(I.complete_before.split("\n").filter(x=>x.startsWith(prefix)),I.complete_after.split("\n").filter(x=>x.startsWith(prefix))));
 const tr=doc("guard5_nfa_type_receipt"),out=raw("guard5_nfa_type_stdout"),pr=doc("guard5_nfa_proof_receipt"),q=doc("guard5_nfa_qualified_receipt");
 ck("NFA original type rejection",tr.status==="REJECTED"&&tr.exit_code===1&&eq(tr.source,I.original)&&tr.public_type_count===27);
 ck("NFA rejected stdout exact",eq(tr.stdout,pin("guard5_nfa_type_stdout")));
 ck("NFA rejected stderr empty",tr.stderr.bytes===0&&tr.stderr.git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
 ck("NFA no proof/provider replay in failed audit",tr.original_subject_proof_recompilations===0&&tr.accepted_provider_source_invocations===0);
 const names=[...out.matchAll(/error: failed to compile definition, consider marking it as 'noncomputable' because it depends on '([^']+)'/g)].map(x=>x[1]);
 ck("NFA seven measured noncomputable definitions",names.length===7&&eq(names,P.nfa_types.rows.filter(x=>x.full_type.startsWith("noncomputable def ")).map(x=>x.name)));
 ck("NFA original source receipt PASS",pr.status==="PASS"&&pr.exit_code===0&&eq(pr.source,P.nfa_source.pin)&&pr.original_invocations===1);
 ck("NFA object exact same original",eq(pr.candidate_object,A.quarantined_original_object)&&pr.candidate_object.git_blob===I.proof_object_unchanged);
 ck("NFA proof stdout retained",pr.stdout.bytes===pin("guard5_nfa_proof_stdout").bytes&&pr.stdout.sha256===pin("guard5_nfa_proof_stdout").sha256);
 ck("NFA seven original printed names",eq(pr.printed_axioms.map(x=>x.declaration),old.audits));
 pr.printed_axioms.forEach(x=>ck("NFA allowed original axioms "+x.declaration,x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
 ck("NFA original qualification remains rejected",q.status==="IMPORT_TYPE_AUDIT_REJECTED"&&q.usable_fresh_object===false&&eq(q.original,pr)&&eq(q.imported_type_audit,tr));
 ck("NFA immutable proof source",eq(H.textPin(P.nfa_source.raw),P.nfa_source.pin)&&A.proof_source.git_blob===I.proof_source_unchanged);
 ck("NFA unchanged audit limits",eq(tr.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
 ck("NFA API original qualified receipt",eq(A.original_qualified_receipt.pin,pin("guard5_nfa_qualified_receipt"))&&A.original_qualified_receipt.raw===raw("guard5_nfa_qualified_receipt"));
 for(const [k,s] of [["proof_receipt","guard5_nfa_proof_receipt"],["proof_stdout","guard5_nfa_proof_stdout"],["original_driver",null],["current_driver","guard5_nfa_driver_current"]])
  ck("NFA API "+k,eq(A[k],s?pin(s):I.original));
 ck("NFA API complete current",A.complete_current_source===I.complete_after);
 ck("NFA same-object gate retained",A.required_next_gate.includes("quarantined")&&A.required_next_gate.includes("Never recompile"));
 ck("NFA current audit not claimed PASS",A.status==="SOURCE_ONLY_IMPORTED_AUDIT_REPAIR_PENDING_NATIVE"||A.status.includes("SOURCE_ONLY"));
 ck("NFA no source holes",!/\bsorry\b|\badmit\b|^\s*axiom\b/m.test(L.leanMask(I.complete_after)));
 return r;
}
function checkCollared(P,H,L){
 const r=[],eq=H.equal,ck=(name,ok)=>r.push({name,pass:!!ok}),raw=k=>P.items[k].raw,pin=k=>P.items[k].pin,doc=k=>JSON.parse(raw(k));
 const I=doc("guard5_collared_inverse"),A=doc("guard5_collared_api"),O=JSON.parse(P.prior_collared_api.raw),old=I.complete_before,cur=I.complete_after;
 ck("Collared old identity",eq(H.textPin(old),I.prior)&&old===P.prior_collared_source.raw);
 ck("Collared current identity",eq(H.textPin(cur),I.current)&&cur===raw("guard5_collared_current"));
 ck("Collared API identity",eq(A.source,I.current));
 ck("Collared one measured operation",I.sequential_operations.length===1&&I.reverse_operations.length===1);
 let f=old;for(const [n,o] of I.sequential_operations.entries()){
  ck("Collared forward span "+n,f.slice(o.offset_utf16,o.offset_utf16+o.remove.length)===o.remove);
  f=f.slice(0,o.offset_utf16)+o.insert+f.slice(o.offset_utf16+o.remove.length);}
 ck("Collared full forward",f===cur);
 let b=cur;for(const [n,o] of I.reverse_operations.entries()){
  ck("Collared reverse span "+n,b.slice(o.offset_utf16,o.offset_utf16+o.remove.length)===o.remove);
  b=b.slice(0,o.offset_utf16)+o.insert+b.slice(o.offset_utf16+o.remove.length);}
 ck("Collared full reverse",b===old);
 ck("Collared exact constant-center proof only",cur===old.replace("  rw [G_collar_iff a b c n (by omega), if_neg (by omega)]\n  omega","  rw [G_collar_iff a b c n (by omega), if_neg (by omega)]\n  have hc : c = 10 ∨ c = 12 ∨ c = 14 ∨ c = 16 ∨ c = 18 := by omega\n  rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega"));
 ck("Collared declaration counts",A.public_declarations.length===6&&A.private_declarations.length===1);
 for(const [aa,oo] of [[A.public_declarations,O.public_declarations],[A.private_declarations,O.private_declarations]])aa.forEach((x,i)=>{
  const y=oo[i];
  ck("Collared name/kind/private "+x.name,x.name===y.name&&x.kind===y.kind&&x.private===y.private);
  ck("Collared full header "+x.name,x.full_header===y.full_header);
  ck("Collared exact extent "+x.name,cur.slice(x.start_utf16,x.end_utf16)===x.full_declaration);
  ck("Collared declaration pin "+x.name,eq(H.textPin(x.full_declaration),x.pin));
  ck("Collared parsed header "+x.name,L.header(cur,{source_start_utf16:x.start_utf16,name:x.name})===x.full_header);
  if(!x.name.endsWith(".odd_guarded_profiles"))ck("Collared other whole body "+x.name,x.full_declaration===y.full_declaration);
 });
 const lines=(s,p)=>s.split("\n").filter(x=>x.startsWith(p));
 ck("Collared five audit lines",A.ordered_audits.length===5&&eq(A.ordered_audits,O.ordered_audits)&&eq(lines(cur,"#print axioms "),A.ordered_audits)&&eq(lines(cur,"#print axioms "),lines(old,"#print axioms ")));
 ck("Collared retained options",eq(A.options,O.options)&&eq(lines(cur,"set_option "),A.options));
 ck("Collared Numeric-only import",eq(A.imports,["P196.OriginalArithmeticGuard.Numeric"])&&eq(lines(cur,"import "),lines(old,"import ")));
 ck("Collared exact dependency record",eq(A.dependency,O.dependency));
 ck("Collared exact scope",A.scope===O.scope);
 const receipt=doc("guard5_collared_receipt"),out=raw("guard5_collared_stdout");
 ck("Collared original failed receipt",receipt.status==="REJECTED"&&receipt.exit_code===1&&eq(receipt.source,I.prior)&&receipt.adoptable_object===false);
 ck("Collared actual one invocation",receipt.original_invocations===1&&receipt.new_guard_source_compiler_invocations===1&&receipt.dependency_cache_compiler_invocations===0);
 ck("Collared exact original stdout",receipt.stdout.bytes===pin("guard5_collared_stdout").bytes&&receipt.stdout.sha256===pin("guard5_collared_stdout").sha256);
 ck("Collared exact one measured error",out.includes("CollaredNine.lean:91:2: error: omega could not prove the goal")&&(out.match(/: error:/g)||[]).length===1);
 ck("Collared old sorryAx remains failed evidence",out.includes("odd_guarded_profiles' depends on axioms: [propext, sorryAx, Quot.sound]"));
 ck("Collared unchanged limits",eq(receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
 ck("Collared current no holes",!/\bsorry\b|\badmit\b|^\s*axiom\b/m.test(L.leanMask(cur)));
 const indexes=[["guard5_collared_index",{source:"guard5_collared_current",api:"guard5_collared_api",inverse:"guard5_collared_inverse",author_review:"guard5_collared_author_review",checks:"guard5_collared_author_checks"}],["guard5_nfa_driver_index",{source:"guard5_nfa_driver_current",api:"guard5_nfa_driver_api",inverse:"guard5_nfa_driver_inverse",checker:"guard5_nfa_driver_author_checker",checks:"guard5_nfa_driver_author_checks",inputs:"guard5_nfa_driver_author_inputs",development:"guard5_nfa_driver_author_development"}]];
 for(const [k,fields]of indexes){const j=doc(k);for(const [field,target]of Object.entries(fields))ck("Index "+k+" "+field,eq(j[field],pin(target)));}
 const available=Object.fromEntries(Object.values(P.items).map(v=>[v.pin.git_blob,v]));
 for(const [k,count]of [["guard5_collared_map",6],["guard5_nfa_driver_map",8]]){
  const m=doc(k);ck("Map exact path count "+k,m.entries.length===count&&new Set(m.entries.map(x=>x.path)).size===count);
  for(const x of m.entries){const p=x.pin||{git_blob:x.sha,bytes:x.bytes,sha256:x.sha256};
   ck("Map identity "+x.path,available[x.sha]&&eq(available[x.sha].pin,p));
   ck("Map no live activation "+x.path,x.type==="blob"&&x.mode==="100644"&&!x.path.endsWith("/ACTIVATE.json"));}}
 return r;
}
return function(P){const H={textPin,equal},L={leanMask,header};const rows=[...checkNfa(P,H,L),...checkCollared(P,H,L)];return {schema:"P196_GUARD5_MEASURED_REPAIR_INDEPENDENT_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),source_invocations:0,provider_invocations:0,driver_invocations:0,finite_enumerations:0};};
})()
