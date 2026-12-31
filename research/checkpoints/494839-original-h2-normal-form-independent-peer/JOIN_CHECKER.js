function checkH2Join(I,H){  function leanMask(raw){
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

const checks=[],eq=(n,a,b)=>checks.push({name:n,pass:H.equal(a,b)}),ok=(n,b)=>checks.push({name:n,pass:!!b}),a=JSON.parse(I.api),c=I.contracts,idx=JSON.parse(I.imageIndex),norm=x=>x.replace(/\s+/g," ").trim();
eq("join.source",H.textPin(I.join),a.source);eq("contract.source",c.source.git_blob,a.source.git_blob);eq("join.imports",I.join.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),a.imports);eq("join.own_count",c.own.length,2);eq("join.names",c.own.map(x=>x.name),a.declarations);eq("join.audits",leanAudits(I.join,a.module),a.audits);eq("join.audit_count",a.audits.length,2);
for(const d of c.own){eq("join.header."+d.name,header(I.join,d),d.full_type);ok("join.body."+d.name,I.join.slice(d.source_start_utf16).startsWith(d.full_declaration.trimEnd()));}
eq("image.source",H.textPin(I.image),{git_blob:c.endpoint.source.git_blob,bytes:c.endpoint.source.bytes,sha256:c.endpoint.source.sha256});
eq("image.index.binding",idx.subjects.find(x=>x.module===c.endpoint.module).source,H.textPin(I.image));eq("image.endpoint.header",header(I.image,c.endpoint),c.endpoint.full_type);ok("image.endpoint.body",I.image.slice(c.endpoint.source_start_utf16).startsWith(c.endpoint.full_declaration.trimEnd()));
const oldDef=I.baseContracts.own_declarations.find(x=>x.name==="ExactForwardImages"),definition=leanMask(oldDef.full_declaration.slice(oldDef.full_declaration.indexOf(":=")+2)).trim();
const tail=c.endpoint.full_type.replace(/^theorem exists_forward_image\s*/,""),colon=topToken(tail,":"),typed="∀ "+tail.slice(0,colon).trim()+", "+tail.slice(colon+1).trim();
eq("exact.Ready_image.signature",norm(definition),norm(typed));
const prior=I.baseContracts.own_declarations.find(x=>x.name==="original_two_step_normal_form_of_image").full_type;
const expected=prior.replace("original_two_step_normal_form_of_image","original_two_step_normal_form").replace("(himage : ExactForwardImages)","").replaceAll("seedWord","(⟨[7], some 18⟩ : Word)");
eq("join.exact.original_endpoint",norm(c.own[1].full_type),norm(expected));
ok("join.image.call",c.own[0].full_declaration.includes("exact P196.OriginalForwardImage.exists_forward_image N A"));ok("join.wrapper.call",c.own[1].full_declaration.includes("original_two_step_normal_form_of_image exact_forward_images M hc hs hseed"));
ok("seed.definitional_identity",I.base.includes("def seedWord : Word := ⟨[7], some 18⟩"));
eq("join.calls",a.source_invocations,0);eq("join.claims",a.claims,{universal_arrival:false,all_N_DFA_obstruction:false,actual196_lychrel_proof:false});
ok("no.bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(leanMask(I.join)));
return{schema:"P196_H2_FINAL_JOIN_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,source_provider_invocations:0};
}