function checkNearFullAPI(I,H){  function leanMask(raw){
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

const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),a=JSON.parse(I.api),idx=JSON.parse(I.index),v=JSON.parse(I.inverse),batch=JSON.parse(I.batch),cache=JSON.parse(I.cache);
eq("api.source",a.source_text,I.source);eq("api.subject",a.subject.source,H.textPin(I.source));eq("index.api",idx.api,H.textPin(I.api));eq("index.source",idx.source,H.textPin(I.source));eq("index.inverse",idx.inverse,H.textPin(I.inverse));eq("api.inverse",a.inverse,H.textPin(I.inverse));
eq("imports",a.imports,(I.source.match(/^import (.+)$/gm)||[]).map(x=>x.slice(7)));eq("own.count",a.own_declarations.length,12);eq("direct.count",a.direct_defining_contracts.length,22);
const providers={...I.providers,[a.subject.module]:{source:H.textPin(I.source),raw:I.source}};
for(const s of a.whole_new_suppliers){eq("supplier.identity."+s.module,H.textPin(s.source_text),s.source);eq("supplier.prior.whole."+s.module,s.source_text,I.providers[s.module].raw);providers[s.module]={source:s.source,raw:s.source_text};const result=batch.results.find(x=>x.module===s.module);eq("supplier.original.result."+s.module,s.exact_original_result,result);eq("supplier.PASS."+s.module,result.status,"PASS");eq("supplier.object."+s.module,s.object,result.original.candidate_object);const row=cache.verified_new_guard_objects.find(x=>x.module===s.module);eq("supplier.cache.object."+s.module,row.fresh.object,s.object);eq("supplier.cache.source."+s.module,row.fresh.source,s.source);}
for(const d of [...a.own_declarations,...a.direct_defining_contracts]){const p=providers[d.module];if(!p)throw Error("Missing provider "+d.module);eq("declaration.source."+d.qualified_name,d.source,p.source);eq("declaration.type."+d.qualified_name,d.full_type,header(p.raw,d));eq("declaration.extent."+d.qualified_name,p.raw.slice(d.source_start_utf16).startsWith(d.full_declaration),true);const q=H.textPin(d.full_declaration);eq("declaration.identity."+d.qualified_name,q,{git_blob:d.declaration_identity.git_blob,bytes:d.declaration_identity.bytes,sha256:d.declaration_identity.sha256});}
eq("ordered.audits",a.audits.map(x=>x.expected_output),leanAudits(I.source,a.subject.module));eq("ordered.count",a.audits.length,10);eq("cache.whole",a.current_original_cache.complete_record,cache);eq("cache.pin",a.current_original_cache.git_blob,H.textPin(I.cache).git_blob);eq("batch.pin",a.measured_evidence.batch,H.textPin(I.batch).git_blob);eq("source.execution",a.source_execution,0);
eq("all.original.source.statuses",batch.results.map(x=>[x.index,x.status]),[[0,"PASS"],[1,"PASS"],[2,"REJECTED"],[4,"PASS"],[5,"REJECTED"]]);
return {schema:"P196_GUARD4_NEARFULL_API_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,source_provider_invocations:0};}