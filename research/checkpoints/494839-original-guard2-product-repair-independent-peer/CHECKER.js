function checkProductMeasuredRepair(I,H){const checks=[];const stable=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);const eq=(n,a,b)=>checks.push({name:n,pass:stable(a)===stable(b)});const ok=(n,x)=>checks.push({name:n,pass:!!x});const pin=(n,r,p)=>eq(n,H.textPin(r),p);  function leanMask(raw){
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

const inv=JSON.parse(I.inverse),api=JSON.parse(I.api),receipt=JSON.parse(I.receipt);pin("old.source",I.old,inv.before);pin("new.source",I.current,inv.after);eq("old.full",I.old,inv.full_before);eq("new.full",I.current,inv.full_after);eq("operation",inv.operation,{before:"    rw [Nat.add_mul, Nat.one_mul] at hn",after:"    rw [Nat.succ_mul] at hn"});eq("old.one_site",I.old.split(inv.operation.before).length,2);eq("new.one_site",I.current.split(inv.operation.after).length,2);eq("whole.forward",I.old.replace(inv.operation.before,inv.operation.after),I.current);eq("whole.reverse",I.current.replace(inv.operation.after,inv.operation.before),I.old);eq("api.module",api.module,"P196.OriginalArithmeticGuard.Product");eq("api.source",api.source,inv.after);eq("api.old",api.prior_source,inv.before);pin("api.inverse",I.inverse,api.inverse);pin("api.receipt",I.receipt,api.original_receipt);pin("api.stdout",I.stdout,api.original_stdout);eq("receipt.source",receipt.source,inv.before);eq("receipt.status",receipt.status,"REJECTED");eq("receipt.exit",receipt.exit_code,1);eq("receipt.invocations",receipt.original_invocations,1);eq("receipt.new_invocations",receipt.new_guard_source_compiler_invocations,1);eq("receipt.provider_invocations",receipt.dependency_cache_compiler_invocations,0);eq("receipt.adoptable",receipt.adoptable_object,false);eq("receipt.limits",receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200});eq("receipt.stdout",receipt.stdout,{bytes:H.textPin(I.stdout).bytes,sha256:H.textPin(I.stdout).sha256});eq("receipt.stderr",receipt.stderr,{bytes:0,sha256:H.textPin("").sha256});eq("original.run",inv.original_run,52936714817);eq("original.job",inv.original_job,163892575043);ok("diagnostic.line",I.stdout.startsWith("P196/OriginalArithmeticGuard/Product.lean:14:8: error:"));ok("diagnostic.successor",I.stdout.includes("hn : (↑a).succ * K ≤ N * K"));ok("diagnostic.failed_audits",I.stdout.includes("sorryAx"));eq("preserved.imports",I.current.split("\n").filter(l=>l.startsWith("import ")),I.old.split("\n").filter(l=>l.startsWith("import ")));eq("preserved.options",I.current.split("\n").filter(l=>l.startsWith("set_option ")),I.old.split("\n").filter(l=>l.startsWith("set_option ")));eq("preserved.audits",I.current.split("\n").filter(l=>l.startsWith("#print axioms ")),api.ordered_audits);eq("audit.count",api.ordered_audits.length,9);eq("public.count",I.types.length,15);eq("public.names",I.types.map(r=>r.name.split(".").pop()),api.public_names);const at=I.old.indexOf(inv.operation.before),delta=I.current.length-I.old.length;for(const r of I.types){eq("type.old."+r.name,header(I.old,r),r.full_type);eq("type.new."+r.name,header(I.current,{...r,source_start_utf16:r.source_start_utf16+(r.source_start_utf16>at?delta:0)}),r.full_type);}ok("fresh.absent803",!JSON.parse(I.ledger).consumed_source_ids.includes(inv.after.git_blob));ok("fresh.distinct",inv.after.git_blob!==inv.before.git_blob);ok("source.no_bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(I.current));eq("no_new_execution",api.actual_new_invocations,0);return{schema:"P196_PRODUCT_MEASURED_REPAIR_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,source_or_provider_invocations:0};}
