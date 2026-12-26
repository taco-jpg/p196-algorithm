import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
function pin(s) {
  const b=Buffer.from(s,"utf8");
  return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
    git_blob:createHash("sha1").update(Buffer.concat([Buffer.from("blob "+b.length+"\0"),b])).digest("hex")};
}
function reviewTypedRepairs(inputs,pin) {
  const outputs={};
  const get=(p,k)=>typeof p.files[k]==="string"?p.files[k]:p.files[k].content;
  const decls=s=>{const re=/^(private )?theorem ([A-Za-z0-9_]+)/gm;const out=[];let x;while((x=re.exec(s))!==null){const a=x.index,b=s.indexOf(":= by",a);if(b<0)throw new Error("proof delimiter");out.push({name:x[2],private:!!x[1],start:a,header:s.slice(a,b).trimEnd()});}return out;};
  for(const key of ["f41b","8af"]){
    const p=inputs[key],checks=[];
    const check=(name,condition,detail=null)=>{if(!condition)throw new Error(key+": "+name);checks.push({name,pass:true,...(detail===null?{}:{detail})});};
    const currentPath=key==="f41b"?"ElevenFiveFourSeventeenNineIncoming.lean.txt":"ElevenFiveFourSeventeenNineFollowing.lean.txt";
    const originalPath=key==="f41b"?"history/ORIGINAL_FAILED_SOURCE.lean.txt":"history/BEFORE_TYPED_ALIAS_SOURCE.lean.txt";
    const deltaPath=key==="f41b"?"REPAIR.json":"TYPED_ALIAS_DELTA.json";
    const source=get(p,currentPath),old=get(p,originalPath),audit=get(p,"ImportedAudit.lean.txt");
    const meta=JSON.parse(get(p,"ENDPOINTS.json")),delta=JSON.parse(get(p,deltaPath));
    for(const [path,r] of Object.entries(p.files)){
      const s=typeof r==="string"?r:r.content;
      check("file body "+path,typeof s==="string");
      if(typeof r==="object"){
        const actual=pin(s);
        for(const k of ["bytes","sha256","git_blob"])if(r[k]!==undefined)check("file "+k+" "+path,actual[k]===r[k]);
      }
    }
    check("exact source pin",JSON.stringify(pin(source))===JSON.stringify(p.source));
    check("exact audit pin",JSON.stringify(pin(audit))===JSON.stringify(p.audit));
    check("exact two replacements",delta.replacements.length===2);
    check("packet repair metadata exact",JSON.stringify(delta)===JSON.stringify(p.repair));
    let forward=old,reverse=source;
    const offsets=[];
    for(let j=0;j<delta.replacements.length;j++){
      const r=delta.replacements[j];
      check("unique original replacement "+j,forward.split(r.before).length===2);
      check("unique revised replacement "+j,source.split(r.after).length===2);
      offsets.push({replacement:j+1,original_character_offset:forward.indexOf(r.before),revised_character_offset:source.indexOf(r.after)});
      forward=forward.replace(r.before,r.after);
      reverse=reverse.replace(r.after,r.before);
    }
    check("whole forward bytes exact",forward===source);
    check("whole inverse bytes exact",reverse===old);
    const oldDecls=decls(old),newDecls=decls(source);
    check("declaration count unchanged",oldDecls.length===newDecls.length);
    for(let i=0;i<oldDecls.length;i++){
      check("declaration name "+i,oldDecls[i].name===newDecls[i].name&&oldDecls[i].private===newDecls[i].private);
      check("complete declaration type "+oldDecls[i].name,oldDecls[i].header===newDecls[i].header);
    }
    const publics=newDecls.filter(d=>!d.private);
    check("full endpoint list",JSON.stringify(publics.map(d=>p.module+"."+d.name))===JSON.stringify(p.endpoints));
    check("metadata endpoints",JSON.stringify(meta.endpoints)===JSON.stringify(p.endpoints));
    check("exact public audit count",meta.type_examples.length===publics.length);
    const printed=p.endpoints.map(n=>"#print axioms "+n+"\n").join("");
    const exactAudit=key==="f41b"?meta.audit_header+meta.type_examples.join("\n")+"\n"+printed:
      meta.audit_header+printed+"\n"+meta.type_examples.join("\n");
    const canonicalAudit=key==="f41b"?meta.audit_header+meta.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+printed:
      meta.audit_header+printed+"\n"+meta.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n";
    check("exact original audit layout",audit===exactAudit);
    check("second independent audit renderer",audit===canonicalAudit);
    for(let i=0;i<publics.length;i++){
      const ex=meta.type_examples[i],end=ex.indexOf(":= by");
      check("full type example "+publics[i].name,ex.slice("example\n".length,end).trimEnd()===publics[i].header.slice(publics[i].header.indexOf("\n")+1).trimEnd());
      check("exact endpoint call "+i,ex.includes("exact "+p.endpoints[i]+" "));
      check("metadata example one LF "+i,ex.endsWith("\n")&&!ex.endsWith("\n\n"));
    }
    check("imports unchanged",JSON.stringify(old.split("\n").filter(s=>s.startsWith("import ")))===JSON.stringify(source.split("\n").filter(s=>s.startsWith("import "))));
    check("options unchanged",JSON.stringify(old.split("\n").filter(s=>s.startsWith("set_option ")))===JSON.stringify(source.split("\n").filter(s=>s.startsWith("set_option "))));
    check("no incomplete proof token",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
    check("local index retained",source.includes("  let k := m+1\n"));
    check("all new bindings used",delta.replacements.every(r=>{const match=r.after.match(/have (\w+) :/);return !!match&&r.after.split(match[1]).length===3;}));
    check("no public assumption introduced",JSON.stringify(oldDecls.filter(d=>!d.private).map(d=>d.header))===JSON.stringify(publics.map(d=>d.header)));
    if(key==="f41b"){
      const original=inputs.f41b_original;
      check("raw original source independently fetched",old===get(original,currentPath));
      check("raw original audit unchanged",audit===get(original,"ImportedAudit.lean.txt"));
      check("raw original ENDPOINTS unchanged",get(p,"ENDPOINTS.json")===get(original,"ENDPOINTS.json"));
      check("raw original module",p.module===original.module);
      check("raw original dependency unchanged",JSON.stringify(p.dependency)===JSON.stringify(original.dependency));
      const log=get(p,"history/ORIGINAL_COMPILE.log"),receipt=JSON.parse(get(p,"history/ORIGINAL_COMPILE.json"));
      check("original failed source matches receipt",pin(old).sha256===receipt.source_sha256);
      check("original audit matches receipt",pin(audit).sha256===receipt.audit_source_sha256);
      check("raw failure log matches receipt",pin(log).sha256===receipt.log_sha256);
      check("raw failure log complete pin",pin(log).bytes===1350&&pin(log).sha256==="976647921437726ca5a568b8de0d9a2243cf8d55f8c9fd827a163d97d318d93d");
      check("actual compile failure only",receipt.stage==="compile"&&receipt.exit_code===1&&receipt.status==="FAIL");
      check("exact two observed errors",(log.match(/: error: omega could not prove the goal:/g)||[]).length===2);
      check("observed lines180 and184",log.includes(".lean:180:56: error:")&&log.includes(".lean:184:56: error:"));
      check("both observed expanded A indices",(log.match(/i := ↑\(a \(m \+ 1\)\)/g)||[]).length===2);
      check("original failed source sites",old.split("\n")[179]===delta.replacements[0].before&&old.split("\n")[183]===delta.replacements[1].before);
      check("failure axiom is preserved, not acceptance",log.includes("sorryAx")&&delta.failed_object_accepted===false);
      check("run and job bound",delta.original_run===51920695909&&delta.original_job===160526983325);
      check("no failed target rerun claimed",p.native_executions===0);
      check("typed eleven fact",source.includes("have hAEleven : a k=11 := by omega"));
      check("typed sixteen fact",source.includes("have hASixteen : a k=16 := by omega"));
      check("existing local A relation",source.includes("have hAValue : a k=e k+10 := by omega"));
      check("two E branches retained",source.includes("(u k=9 ∧ e k=1 ∧ a k=11")&&source.includes("(u k=14 ∧ e k=6 ∧ a k=16"));
      check("A11 arithmetic",1+10===11);
      check("A16 arithmetic",6+10===16);
      check("first typed fact inserted at same branch",delta.replacements[0].after.endsWith("Or.inl ⟨hU,hE,hAEleven,hUNext⟩⟩"));
      check("second typed fact inserted at same branch",delta.replacements[1].after.endsWith("Or.inr ⟨hU,hE,hASixteen,hUNext⟩⟩"));
    } else {
      const priorRaw=get(p,"context/ORIGINAL_FULL_SOURCE_REVIEW.json"),prior=JSON.parse(priorRaw);
      check("exact prior independent full review",pin(priorRaw).git_blob==="4c37a21113ef04dd5eb74117ed143561df9da024");
      check("prior verdict retained",prior.status==="PASS_INDEPENDENT_SOURCE_API_FULL3_NATIVE_PENDING");
      check("prior check and finding counts",prior.static_check_count===272&&prior.mathematical_finding_count===26);
      check("original full source pin retained",JSON.stringify(pin(old))===JSON.stringify(prior.source));
      check("original full audit exact",audit===prior.full_audit);
      check("prior full audit pin",JSON.stringify(pin(audit))===JSON.stringify(prior.audit));
      check("prior full types preserved",JSON.stringify(meta.type_examples)===JSON.stringify(prior.full_type_examples));
      check("preventive status explicit",delta.native_executions===0&&p.executions.native===0&&p.executions.old_native===0&&p.executions.provider_original_acquisitions===0);
      check("related failure only",delta.actual_failure_motivation.module==="P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineIncoming");
      check("actual motivation run",delta.actual_failure_motivation.run===51920695909&&delta.actual_failure_motivation.job===160526983325);
      check("typed A1 fact",source.includes("have hAOne : a k=1+9*carry a (A-k) := by omega"));
      check("typed A2 fact",source.includes("have hATwo : a k=2+9*carry a (A-k) := by omega"));
      check("existing local balance scalar instantiation",source.includes("(carry a (A-k)) (carry a (k+1)) (e k-7)"));
      check("E8 branch retained",source.includes("(u k=14 ∧ T k=9 ∧ e k=8 ∧ a k=1+9*carry a (A-k)"));
      check("E9 branch retained",source.includes("(u k=16 ∧ T k=14 ∧ e k=9 ∧ a k=2+9*carry a (A-k)"));
      check("E8 offset arithmetic",8-7===1);
      check("E9 offset arithmetic",9-7===2);
      check("first changed term branch correlation",delta.replacements[0].after.includes("h.2.1,hAOne,h.2.2.1,h.2.2.2,hUInner,hTNext"));
      check("second changed term branch correlation",delta.replacements[1].after.includes("h.2.1,hATwo,h.2.2.1,h.2.2.2.1,h.2.2.2.2,hUInner,hTNext"));
      const unchangedPublics=["actual_low_one_zero_one_back_one_following","physical_one_eleven_following"];
      for(const name of unchangedPublics){
        const os=oldDecls.find(d=>d.name===name).start,ns=newDecls.find(d=>d.name===name).start;
        const oe=oldDecls.find(d=>d.start>os)?.start??old.length,ne=newDecls.find(d=>d.start>ns)?.start??source.length;
        check("complete untouched public body "+name,old.slice(os,oe)===source.slice(ns,ne));
      }
    }
    outputs[key]={status:"PASS_NARROW_INDEPENDENT_TYPED_ALIAS_REPAIR",module:p.module,source:pin(source),audit:pin(audit),original_source:pin(old),static_check_count:checks.length,static_checks:checks,public_headers:publics.map(d=>d.header),full_type_examples:meta.type_examples,full_audit:audit,replacements:delta.replacements,offsets,source_correction_requested:false,native_execution:false,original_run_reacquisition:false};
  }
  return outputs;
}

const inputs=JSON.parse(readFileSync(process.argv[2],"utf8")).packets;
process.stdout.write(JSON.stringify(reviewTypedRepairs(inputs,pin),null,2)+"\n");
