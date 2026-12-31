function runCollaredNinePeer(P){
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

function checkCollaredNine(P,H,L){
 const a=JSON.parse(P.api),r=JSON.parse(P.receipt),q=JSON.parse(P.qualified),t=JSON.parse(P.typeReceipt),cache=JSON.parse(P.guard4cache);
 const checks=[],findings=[];const eq=H.equal;
 function ok(name,value){checks.push({name,pass:!!value});if(!value)findings.push(name);}
 function pin(raw,p,name){const h=H.textPin(raw);for(const k of ["git_blob","bytes","sha256"])ok(name+" "+k,h[k]===p[k]);}
 pin(P.source,a.source,"current whole source");pin(P.numeric,a.dependency.source,"exact Numeric source");
 pin(P.receipt,a.dependency.receipt,"Numeric original receipt");pin(P.qualified,a.dependency.qualified_receipt,"Numeric qualified receipt");pin(P.typeReceipt,a.dependency.type_receipt,"Numeric passed type receipt");
 ok("module scope",a.module==="P196.OriginalArithmeticGuard.CollaredNine");
 ok("only actual Numeric import",eq(a.imports,["P196.OriginalArithmeticGuard.Numeric"])&&eq([...P.source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),a.imports));
 const all=[...a.public_declarations,...a.private_declarations].sort((x,y)=>x.start_utf16-y.start_utf16);
 const mask=L.leanMask(P.source),starts=[...mask.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([^\s(:{]+)/gm)];
 ok("six public and one private declaration",a.public_declarations.length===6&&a.private_declarations.length===1&&starts.length===7);
 for(let i=0;i<all.length;i++){
   const d=all[i],n=starts[i];
   ok("exact name and offset "+i,d.name===a.module+"."+n[1]&&d.start_utf16===n.index);
   ok("complete source extent "+i,P.source.slice(d.start_utf16,d.end_utf16)===d.full_declaration);
   ok("full declaration header "+i,L.header(P.source,{name:d.name,source_start_utf16:d.start_utf16})===d.full_header);
   pin(d.full_declaration,d.pin,"exact declaration "+i);
   ok("private/public exact "+i,d.private===d.full_header.startsWith("private "));
 }
 ok("all options match",eq([...P.source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),a.options));
 ok("five audit commands match",eq([...P.source.matchAll(/^#print axioms .+$/gm)].map(x=>x[0]),a.ordered_audits)&&a.ordered_audits.length===5);
 const ordered=L.leanAudits(P.source,a.module),expectedAudit=a.ordered_audits.map(x=>a.module+"."+x.slice("#print axioms ".length));
 ok("qualified public audit names",eq(ordered,expectedAudit)&&ordered.every(x=>!x.startsWith("_private.")));
 ok("no added axiom or placeholder",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(mask.replace(/#print axioms[^\n]*/g,"")));
 ok("literal collar shape",P.source.includes("⟨([a] ++ List.replicate n 9) ++ [b], some c⟩"));
 ok("arbitrary length prefix induction",P.source.includes("induction n with")&&P.source.includes("pairMod33 ([a] ++ List.replicate n 9)"));
 ok("both exceptions removed by length",P.source.includes("collar_ne_singleton a b c n 7 18")&&P.source.includes("collar_ne_singleton a b c n 15 16"));
 ok("even residue exact",P.source.includes("then (2 * a + 20 * b + c) % 33"));
 ok("odd residue exact",P.source.includes("else (2 * a + 2 * b + 15 + 10 * c) % 33"));
 const driverExamples=[...P.driver.matchAll(/^example :[\s\S]*?:= @([^\n]+)/gm)];
 ok("six imported type examples",driverExamples.length===6);
 const squash=x=>x.replace(/\s+/g," ").trim();
 for(let i=0;i<6;i++){
   const d=a.public_declarations[i],ex=L.expectedExample(d.full_header,{name:d.name});
   ok("complete imported type "+d.name,squash(ex)===squash(driverExamples[i][0]));
   ok("direct imported declaration "+i,driverExamples[i][1]===d.name);
 }
 ok("driver exact five audit names",eq([...P.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),ordered));
 ok("driver exact subject import",P.driver.startsWith("import "+a.module+"\n"));
 ok("Numeric original PASS",r.status==="PASS"&&r.exit_code===0&&r.adoptable_object===true&&r.original_invocations===1);
 ok("Numeric source/object original bindings",eq(r.source,a.dependency.source)&&eq(r.candidate_object,a.dependency.object));
 ok("Numeric qualified receipt exact",eq(q.original,r)&&q.status==="PASS"&&q.usable_fresh_object===true);
 ok("Numeric imported types actually passed",q.imported_type_audit.status==="PASS"&&eq(q.imported_type_audit,t)&&t.public_type_count===18&&t.exit_code===0);
 const restored=cache.restored_rows.find(x=>x.module===a.dependency.module);
 ok("Numeric object exactly restored in Guard4",eq(restored.source,a.dependency.source)&&eq(restored.object,a.dependency.object));
 ok("Numeric restoration retained original receipt pins",eq(restored.member_pins.receipt,a.dependency.receipt)&&eq(restored.member_pins.qualified_receipt,a.dependency.qualified_receipt));
 ok("no runtime requirement on the failed NFA",!a.imports.some(x=>x.includes("FiniteNFA")));
 ok("explicit no entry/universal safety scope",a.scope.includes("No actual196 entry")&&a.scope.includes("all-N"));
 ok("author finite check is qualified",a.finite_arithmetic_diagnostic.qualification.includes("not a Lean proof")&&a.status==="SOURCE_ONLY_UNCOMPILED");
 return {schema:"P196_COLLARED_NINE_INDEPENDENT_SOURCE_API_CHECKS_V1",comparisons:checks.length,checks,findings,ordered_audits:ordered,source_invocations:0,certificate_evaluations:0,numerical_replication:0};
}
return checkCollaredNine(P,{textPin,equal},{leanMask,header,leanAudits,topToken,expectedExample});
}
