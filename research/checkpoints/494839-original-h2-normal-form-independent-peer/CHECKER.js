function checkH2(I,H){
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

const L={leanMask,header,leanAudits};
const checks=[],eq=(n,a,b)=>checks.push({name:n,pass:H.equal(a,b)}),ok=(n,b)=>checks.push({name:n,pass:!!b}),a=JSON.parse(I.api),c=I.contracts,s=I.source;
eq("source.pin",H.textPin(s),a.source);eq("contracts.source",c.source,a.source);eq("module",a.module,"P196.OriginalArithmeticGuard.TwoStepRefinement");eq("imports",s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),a.imports);
eq("public.count",c.own_declarations.filter(x=>x.visibility==="public").length,12);eq("all.count",c.own_declarations.length,14);eq("public.names",c.own_declarations.filter(x=>x.visibility==="public").map(x=>x.name),a.public_names);
eq("audits",s.split("\n").filter(x=>x.startsWith("#print axioms ")),a.audits);eq("audit.count",a.audits.length,8);eq("audit.resolution",L.leanAudits(s,a.module),a.audits.map(x=>a.module+"."+x.slice(14)));
for(const d of c.own_declarations){eq("own.header."+d.name,L.header(s,d),d.full_type);ok("own.body."+d.name,s.slice(d.source_start_utf16).startsWith(d.full_declaration.trimEnd()));}
for(const[n,p]of Object.entries(I.providers))eq("supplier.identity."+n,H.textPin(p.raw),p.source);
for(const d of c.direct_contracts){const p=I.providers[d.module];eq("contract.source."+d.name,d.source,p.source);eq("contract.header."+d.name,L.header(p.raw,d),d.full_type);ok("contract.body."+d.name,p.raw.slice(d.source_start_utf16).startsWith(d.full_declaration.trimEnd()));}
const last=c.own_declarations.find(x=>x.name==="original_two_step_normal_form_of_image");
ok("explicit.image.premise",last.full_type.includes("(himage : ExactForwardImages)"));
ok("exact.language",last.full_type.includes("(∀ v : Word, P.accepts v ↔ H2 M v)"));
ok("original.premises",last.full_type.includes("(hc : Closed M) (hs : Safe M) (hseed : M.accepts seedWord)"));
ok("no.copied_private_geometry",!s.includes("width_foldPrefix"));
eq("source.calls",a.source_invocations,0);eq("status",a.status,"SOURCE_ONLY_NOT_COMPILED");
ok("no.bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(L.leanMask(s)));
return{schema:"P196_H2_SOURCE_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,source_or_provider_invocations:0};
}