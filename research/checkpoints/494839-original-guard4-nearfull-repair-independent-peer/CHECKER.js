function checkNearFullRepair(I,H){  function leanMask(raw){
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

const c=[],eq=(name,a,b)=>c.push({name,pass:H.equal(a,b)}),v=JSON.parse(I.inverse),r=JSON.parse(I.receipt),old=v.complete_original,now=I.source;
function decls(raw){const mask=leanMask(raw);const rows=[...mask.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|opaque)\s+([^\s(:{]+)/gm)].map(m=>({name:m[1],source_start_utf16:m.index}));
return rows.map(x=>{const tail=mask.slice(x.source_start_utf16);const next=/\n(?:import|namespace|open|set_option|attribute|#print|end|(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|inductive|opaque))\b/.exec(tail);const full=raw.slice(x.source_start_utf16,next?x.source_start_utf16+next.index:raw.length).trimEnd();return {...x,full_type:header(raw,x),full_declaration:full};});}
eq("old.identity",H.textPin(old),v.original);eq("current.identity",H.textPin(now),v.successor);eq("current.complete",now,v.complete_successor);eq("operations.count",v.operations.length,3);
let f=old;for(const [i,o]of v.operations.entries()){eq("forward.unique."+i,f.split(o.before).length-1,1);eq("forward.offset."+i,f.indexOf(o.before),o.start_utf16);f=f.replace(o.before,o.after);}eq("whole.forward",f,now);
let b=now;for(const [i,o]of [...v.operations].reverse().entries()){eq("reverse.unique."+i,b.split(o.after).length-1,1);b=b.replace(o.after,o.before);}eq("whole.reverse",b,old);
const a=decls(old),n=decls(now),m=new Map(n.map(x=>[x.name,x])),changed=new Set(v.operations.map(x=>x.declaration));
eq("old.count",a.length,12);eq("current.count",n.length,12);eq("all.names",a.map(x=>x.name),n.map(x=>x.name));
for(const d of a){eq("header."+d.name,m.get(d.name).full_type,d.full_type);if(!changed.has(d.name))eq("body."+d.name,m.get(d.name).full_declaration,d.full_declaration);}
eq("unmodified.declarations",a.filter(d=>!changed.has(d.name)).length,9);
for(const x of ["import","set_option","open","namespace"]){eq("retained."+x,now.match(new RegExp("^"+x+" .+$","gm")),old.match(new RegExp("^"+x+" .+$","gm")));}
eq("audits.literal",now.match(/^#print axioms .+$/gm),old.match(/^#print axioms .+$/gm));eq("audits.count",now.match(/^#print axioms .+$/gm).length,10);
eq("audits.qualified",leanAudits(now,"P196.OriginalArithmeticGuard.NearFullEntry"),leanAudits(old,"P196.OriginalArithmeticGuard.NearFullEntry"));
eq("receipt.old",r.source,v.original);eq("receipt.rejected",r.status,"REJECTED");eq("receipt.exit",r.exit_code,1);eq("receipt.entry",r.original_invocations,1);eq("receipt.noobject",r.adoptable_object,false);eq("receipt.empty.stderr",r.stderr.bytes,0);
eq("stdout.bytes",H.textPin(I.stdout).bytes,r.stdout.bytes);eq("stdout.hash",H.textPin(I.stdout).sha256,r.stdout.sha256);
eq("stdout.embedded",I.stdout,v.evidence.stdout.text);eq("receipt.embedded",r,v.evidence.receipt.record);
eq("measured.lines",[...I.stdout.matchAll(/NearFullEntry\.lean:(\d+):\d+: error:/g)].map(x=>Number(x[1])),[27,43,219]);
eq("three.measured.declarations",v.operations.map(x=>x.declaration),["flat_outer_le_nine","flat_eighteen_column","foldPrefix_uniform_odd"]);
eq("width.exact",v.operations[0].after,"  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt ha.1), hF] at he\n");
eq("dead.goal.only",v.operations[1].before.replace("    rfl\n",""),v.operations[1].after);
eq("literal.record.exact",v.operations[2].after,"  unfold foldPrefix inputCenter\n  rw [hHalf, if_neg hOdd]\n  exact congrArg (fun xs => (⟨xs, some (q n)⟩ : Word)) hList\n");
eq("no.new.axiom",/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(leanMask(now)),false);
return {schema:"P196_GUARD4_NEARFULL_REPAIR_INDEPENDENT_STATIC_V1",comparisons:c.length,failures:c.filter(x=>!x.pass),checks:c,source_provider_invocations:0};}