function validateRawPhase48(files,hash,declaration){
 const data=JSON.parse(files["extraction.json"]), subject=data.subject;
 const raw=files[subject.filename], old=files["original/RootEightPhaseFortyThreeTwoPhaseFortyEightPullback.lean"];
 const checks=[]; function check(label,ok){checks.push({label,passed:!!ok});if(!ok)throw Error(label);}
 check("fixed raw hash",hash.sha256(raw)===subject.source_sha256);
 check("fixed raw bytes",hash.utf8(raw).length===subject.source_bytes);
 check("fixed original hash",hash.sha256(old)===data.origin.source_sha256);
 const inverse=s=>data.changes.exact_name_replacements.reduce((t,[a,b])=>t.split(b).join(a),s);
 for(const row of data.inverse_body_checks){
  const orig=declaration(old,row.name,"body"), now=inverse(declaration(raw,row.name,"body"));
  check("exact inverse body "+row.name,orig===now&&hash.sha256(orig)===row.original_body_sha256);
 }
 for(const name of data.kept_definitions)check("exact inverse definition "+name,
  declaration(old,name,"definition")===inverse(declaration(raw,name,"definition")));
 check("exact residual definition",inverse(declaration(raw,"phase48SourceResidual","definition"))===
  files["original/sixPhase48Residual.lean.txt"].trimEnd());
 const alias=/macro "ffba_phase48_raw_reverse_digits_cons"[\s\S]*?(?=\n\n)/.exec(raw);
 check("exact private helper alias",!!alias&&inverse(alias[0])===files["original/private_helper_alias.lean.txt"].trimEnd());
 const imports=[...raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("exact direct imports",JSON.stringify(imports)===JSON.stringify(subject.direct_imports));
 check("three bodies",[...raw.matchAll(/^(?:private )?theorem /gm)].length===3);
 check("one public endpoint",[...raw.matchAll(/^theorem /gm)].length===1);
 check("four definitions",[...raw.matchAll(/^(?:def|abbrev) /gm)].length===4);
 check("one explicit audit",raw.match(/^#print axioms /gm)?.length===1);
 check("no forbidden proof construction",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)\b/.test(raw));
 const core=JSON.parse(files["authority/core607.json"]);
 check("authority count607",core.accepted_count===607&&core.pairs.length===607);
 const authority=new Map(core.pairs.map((p,j)=>[p.module,{...p,accepted_ordinal:j+1}]));
 const closure=JSON.parse(files["accepted_closure.json"]).pairs,seen=new Set(closure.map(p=>p.module));
 check("closure81",closure.length===81&&seen.size===81);
 for(const row of closure){const a=authority.get(row.module);check("accepted tuple "+row.module,
  JSON.stringify(a)===JSON.stringify(row));check("pre514 "+row.module,row.accepted_ordinal<=514);
  for(const m of row.imports.filter(x=>x.startsWith("P196.")))check("closed edge "+row.module+" -> "+m,seen.has(m));}
 check("direct supplier present",seen.has(subject.direct_imports[0]));
 check("direct source hash",hash.sha256(files["support/RootEightPhaseFifteenTwelveOneSecond.lean"])===
  authority.get(subject.direct_imports[0]).source_sha256);
 check("native unexecuted",data.native==="UNEXECUTED"&&subject.native==="UNEXECUTED");
 return {schema:"ffba-source-only-validation-v1",passed:checks.every(c=>c.passed),checks,check_count:checks.length,
  native_executions:0,kernel_replays:0,acceptance_intakes:0,scope:"Exact extraction and import metadata only; not a Lean check."};
}