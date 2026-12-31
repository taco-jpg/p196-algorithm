function checkNumericMeasuredRepair(I,H){const checks=[];const stable=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);const eq=(n,a,b)=>checks.push({name:n,pass:stable(a)===stable(b)});const ok=(n,x)=>checks.push({name:n,pass:!!x});const pin=(n,r,p)=>eq(n,H.textPin(r),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});  function leanMask(raw){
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

const inv=JSON.parse(I.inverse),api=JSON.parse(I.api),receipt=JSON.parse(I.receipt),index=JSON.parse(I.index),handoff=JSON.parse(I.handoff),map=JSON.parse(I.map);
pin("old.source",I.old,inv.original);pin("new.source",I.current,inv.successor);
eq("old.full",I.old,inv.original_source);eq("new.full",I.current,inv.successor_source);
eq("source.api.full",I.current,api.source_text);eq("operation.count",inv.operations.length,3);
let f=I.old;for(const o of inv.operations){eq("forward.site."+o.label,f.slice(o.start_utf16,o.start_utf16+o.before.length),o.before);eq("forward.unique."+o.label,f.split(o.before).length,2);f=f.slice(0,o.start_utf16)+o.after+f.slice(o.start_utf16+o.before.length);}
eq("whole.forward",f,I.current);
let r=I.current;for(const o of [...inv.operations].reverse()){eq("reverse.site."+o.label,r.slice(o.start_utf16,o.start_utf16+o.after.length),o.after);r=r.slice(0,o.start_utf16)+o.before+r.slice(o.start_utf16+o.after.length);}
eq("whole.reverse",r,I.old);eq("api.operations",api.repair.operations,inv.operations);
eq("api.subject",api.subject.source,inv.successor);eq("api.module",api.subject.module,"P196.OriginalArithmeticGuard.Numeric");
pin("api.inverse",I.inverse,api.addition_inverse);pin("index.api",I.api,index.API);pin("index.source",I.current,index.source);pin("index.inverse",I.inverse,index.inverse);
eq("index.original",index.original_source,inv.original);eq("handoff.source",handoff.source,inv.successor);eq("handoff.API",handoff.API,index.API);eq("handoff.index",handoff.index,H.textPin(I.index));eq("handoff.inverse",handoff.inverse,index.inverse);
pin("evidence.stdout",I.stdout,inv.evidence.stdout);pin("evidence.receipt",I.receipt,inv.evidence.receipt);
eq("embedded.stdout",inv.evidence.stdout.text,I.stdout);eq("embedded.receipt",inv.evidence.receipt.record,receipt);
eq("receipt.source",receipt.source,inv.original);eq("receipt.status",receipt.status,"REJECTED");eq("receipt.exit",receipt.exit_code,1);
eq("receipt.original_invocations",receipt.original_invocations,1);eq("receipt.new_guard_calls",receipt.new_guard_source_compiler_invocations,1);eq("receipt.provider_calls",receipt.dependency_cache_compiler_invocations,0);
eq("receipt.adoptable",receipt.adoptable_object,false);eq("receipt.historical_reuse",receipt.historical_object_reused,false);eq("receipt.ledger_writes",receipt.historical_registry_or_ledger_writes,0);
eq("receipt.limits",receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200});
eq("receipt.stdout",receipt.stdout,{bytes:H.textPin(I.stdout).bytes,sha256:H.textPin(I.stdout).sha256});
eq("receipt.stderr",receipt.stderr,{bytes:0,sha256:H.textPin("").sha256});
const errors=[...I.stdout.matchAll(/Numeric\.lean:(\d+):17: error: application type mismatch/g)].map(x=>Number(x[1]));eq("diagnostic.exact_locations",errors,[292,295,298]);
eq("diagnostic.sorryAudits",I.stdout.split("\n").filter(x=>x.includes("sorryAx")).map(x=>x.match(/^'([^']+)'/)[1]),["P196.OriginalArithmeticGuard.ready_foldPrefix","P196.OriginalArithmeticGuard.G_original_closed"]);
eq("diagnostic.width_mismatch_count",I.stdout.split("↑i < width (foldPrefix L q) : Prop").length-1,3);
eq("measured.run",api.current_execution_qualification.original_guard2_run,52936714817);eq("fresh.execution",api.current_execution_qualification.new_source_executed,false);eq("native.calls",api.native_calls,0);
const imports=s=>s.split("\n").filter(l=>l.startsWith("import "));
const options=s=>s.split("\n").filter(l=>l.startsWith("set_option "));
const auditLines=s=>s.split("\n").filter(l=>l.startsWith("#print axioms "));
eq("imports.literal",imports(I.old),imports(I.current));eq("imports.api",imports(I.current).map(x=>x.slice(7)),api.imports);
eq("options.literal",options(I.old),options(I.current));eq("options.api",options(I.current),api.options);
eq("audits.literal",auditLines(I.old),auditLines(I.current));eq("audits.api",auditLines(I.current),api.audits.map(x=>x.command));eq("audits.count",api.audits.length,13);
eq("audits.resolution",leanAudits(I.current,api.subject.module),api.audits.map(x=>x.qualified_name));

function declarations(s){const mask=leanMask(s),re=/^(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/gm;return[...mask.matchAll(re)].map(m=>({name:m[1],start:m.index}));}
const oldD=declarations(I.old),newD=declarations(I.current);eq("all.named.count",newD.length,40);eq("named.order",oldD.map(x=>x.name),newD.map(x=>x.name));eq("named.api",newD.map(x=>x.name),api.own_declarations.map(x=>x.name));
for(const d of api.own_declarations){const o=oldD.find(x=>x.name===d.name),n=newD.find(x=>x.name===d.name);ok("declaration.present."+d.name,o&&n);if(!o||!n)continue;eq("declaration.offset."+d.name,n.start,d.source_start_utf16);eq("header.old."+d.name,header(I.old,{name:d.name,source_start_utf16:o.start}),d.full_type);eq("header.new."+d.name,header(I.current,{name:d.name,source_start_utf16:n.start}),d.full_type);eq("body.current."+d.name,I.current.slice(n.start,n.start+d.full_declaration.length),d.full_declaration);pin("body.identity."+d.name,d.full_declaration,d.declaration_identity);eq("body.source."+d.name,d.source,inv.successor);if(d.name!=="ready_foldPrefix")eq("body.unchanged."+d.name,I.old.slice(o.start,o.start+d.full_declaration.length),d.full_declaration);}
eq("public_types.count",I.types.length,18);
for(const d of I.types){const name=d.name.split(".").pop(),o=oldD.find(x=>x.name===name),n=newD.find(x=>x.name===name);eq("public_driver.old."+name,header(I.old,{...d,source_start_utf16:o.start}),d.full_type);eq("public_driver.current."+name,header(I.current,{...d,source_start_utf16:n.start}),d.full_type);}
eq("direct.count",api.direct_defining_contracts.length,31);
for(const p of I.providers)pin("provider.whole."+p.pin.git_blob,p.raw,p.pin);
for(const d of api.direct_defining_contracts){const p=I.providers.find(x=>x.pin.git_blob===d.source.git_blob);ok("direct.whole.present."+d.qualified_name,!!p);if(!p)continue;eq("direct.full."+d.qualified_name,p.raw.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length),d.full_declaration);eq("direct.type."+d.qualified_name,header(p.raw,d),d.full_type);pin("direct.identity."+d.qualified_name,d.full_declaration,d.declaration_identity);}
const repaired=api.own_declarations.find(x=>x.name==="ready_foldPrefix").full_declaration;
eq("transport.count",repaired.split("simpa only [width_foldPrefix ha] using i.isLt").length-1,3);
eq("transport.bound.count",repaired.split("have hiL : i.val < L := by").length-1,3);
eq("columns.converted.count",repaired.split("hc i.val hiL").length-1,3);
ok("coefficient.same_Admissible",repaired.includes("exact ha.2.2.1 i.val hiL"));
ok("symmetry.same_Admissible",repaired.includes("exact ha.2.2.2.1 i.val hiL"));
ok("center.same_Admissible",repaired.includes("exact ha.2.2.2.2 i.val hiL hi"));
ok("reflected.same_bound",repaired.includes("hc (L - 1 - i.val) (by omega)"));
ok("foldback.literal",repaired.includes("exact foldPrefix_congr _ _ _ hc"));
eq("map.entries",map.length,9);eq("map.paths.unique",new Set(map.map(x=>x.path)).size,map.length);
for(const row of map){ok("map.mode."+row.path,row.mode==="100644"&&row.type==="blob");const raw=I.artifacts[row.sha];ok("map.available."+row.path,typeof raw==="string");if(typeof raw==="string")eq("map.identity."+row.path,H.textPin(raw).git_blob,row.sha);}
ok("fresh.distinct",inv.original.git_blob!==inv.successor.git_blob);ok("fresh.absent803",!JSON.parse(I.ledger).consumed_source_ids.includes(inv.successor.git_blob));ok("no_proof_bypass",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|^\s*axiom\b)/m.test(leanMask(I.current)));
return {schema:"P196_NUMERIC_MEASURED_REPAIR_INDEPENDENT_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,source_or_provider_invocations:0};
}