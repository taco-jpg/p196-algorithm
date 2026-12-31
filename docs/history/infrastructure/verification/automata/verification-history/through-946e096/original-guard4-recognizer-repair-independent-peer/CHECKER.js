function checkRecognizerRepair(I,H){  function leanMask(raw){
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

const c=[],eq=(name,a,b)=>{c.push({name,pass:H.equal(a,b)});},a=JSON.parse(I.api),v=JSON.parse(I.inverse),r=JSON.parse(I.receipt);
function decls(raw){const mask=leanMask(raw);const rows=[...mask.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|opaque)\s+([^\s(:{]+)/gm)].map(m=>({name:m[1],source_start_utf16:m.index}));
return rows.map(x=>{const tail=mask.slice(x.source_start_utf16);const next=/\n(?:import|namespace|open|set_option|attribute|#print|end|(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|inductive|opaque))\b/.exec(tail);const full=raw.slice(x.source_start_utf16,next?x.source_start_utf16+next.index:raw.length).trimEnd();return {...x,full_type:header(raw,x),full_declaration:full};});}
eq("source.identity",H.textPin(I.source),a.source);
eq("original.identity",H.textPin(v.original_source),a.prior_source);
eq("inverse.current.identity",H.textPin(v.successor_source),a.source);
eq("source.same.current",I.source,v.successor_source);
eq("one.operation",v.operations.length,1);
let f=v.original_source;for(const [i,o] of v.operations.entries()){eq("forward.unique."+i,f.split(o.before).length-1,1);f=f.replace(o.before,o.after);}eq("whole.forward",f,I.source);
let b=I.source;for(const [i,o] of [...v.operations].reverse().entries()){eq("inverse.unique."+i,b.split(o.after).length-1,1);b=b.replace(o.after,o.before);}eq("whole.reverse",b,v.original_source);
const old=decls(v.original_source),now=decls(I.source),named=new Map(now.map(x=>[x.name,x]));
eq("old.declaration.count",old.length,18);eq("new.declaration.count",now.length,19);
eq("old.public.order",old.map(x=>x.name),a.public_names);
for(const x of old){eq("retained.type."+x.name,named.get(x.name)?.full_type,x.full_type);eq("retained.body."+x.name,named.get(x.name)?.full_declaration,x.full_declaration);}
const helper=named.get("exception_dead_state_val");
eq("helper.exact",helper.full_declaration,"private theorem exception_dead_state_val : (3 : Fin 4).val = 3 := rfl");
eq("attribute.exact",(I.source.match(/^attribute.*$/gm)||[]),["attribute [local simp] exception_dead_state_val"]);
eq("attribute.local",I.source.includes("attribute [local simp] exception_dead_state_val"),true);
eq("helper.before.measured.callers",helper.source_start_utf16<named.get("exceptionStep_nonzero").source_start_utf16,true);
eq("imports.exact",I.source.match(/^import .+$/gm),v.original_source.match(/^import .+$/gm));
eq("imports.api",I.source.match(/^import .+$/gm).map(x=>x.slice(7)),a.imports);
eq("options.exact",I.source.match(/^set_option .+$/gm),v.original_source.match(/^set_option .+$/gm));
eq("audit.literal.exact",I.source.match(/^#print axioms .+$/gm),v.original_source.match(/^#print axioms .+$/gm));
eq("audit.api",I.source.match(/^#print axioms .+$/gm),a.audits);
eq("audit.count",a.audits.length,11);
eq("audit.qualified.exact",leanAudits(I.source,a.module),leanAudits(v.original_source,a.module));
eq("receipt.original.source",r.source,a.prior_source);eq("receipt.rejected",r.status,"REJECTED");eq("receipt.exit",r.exit_code,1);eq("receipt.entry",r.original_invocations,1);
eq("receipt.not.adoptable",r.adoptable_object,false);eq("receipt.stderr.empty",r.stderr.bytes,0);
eq("stdout.receipt.sha",H.textPin(I.stdout).sha256,r.stdout.sha256);eq("stdout.receipt.bytes",H.textPin(I.stdout).bytes,r.stdout.bytes);
eq("stdout.author.pin",H.textPin(I.stdout),a.evidence.stdout);
eq("receipt.author.pin",H.textPin(I.receipt),a.evidence.receipt);
eq("measured.lines",[...I.stdout.matchAll(/Recognizer\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1])),[105,106,133,134]);
eq("measured.explicit.dead.val",I.stdout.includes("⊢ ¬↑3 = 0")&&I.stdout.includes("↑3 = 1")&&I.stdout.includes("↑3 = 2"),true);
eq("no.added.placeholder",/\b(?:sorry|admit|axiom)\b/.test(leanMask(helper.full_declaration)),false);
return {schema:"P196_GUARD4_RECOGNIZER_REPAIR_INDEPENDENT_STATIC_V1",comparisons:c.length,failures:c.filter(x=>!x.pass),checks:c,source_provider_invocations:0};}