function verifyPhase11Source04() {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const b=load("Phase11Repair04LibraryBodies"),p=load("Phase11Repair04Packet"),a=JSON.parse(b["API_EVIDENCE.json"]),iv=JSON.parse(b["EXACT_SOURCE_INVERSE.json"]),di=JSON.parse(b["EXACT_DEPENDENCY_INVERSE.json"]),d=JSON.parse(b["ACCEPTED_DEPENDENCIES.json"]),oldD=JSON.parse(b["history/source03_ACCEPTED_DEPENDENCIES.json"]),m=load("Actual622Map");
 const before=b["history/source03_failed/EightBulkPhaseElevenTailRestriction.lean"],after=b["source/EightBulkPhaseElevenTailRestriction.lean"],checks=[];
 const eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));
 function ck(name,v){checks.push({name,pass:!!v});if(!v)throw Error(name)}
 function pin(t,r,n){const z=G.textPin(t);ck(n+" Git",z.git_blob===r.git_blob);ck(n+" SHA256",z.sha256===r.sha256);ck(n+" bytes",z.bytes===r.bytes)}
 function one(t,x,y,n){ck(n+" unique",t.split(x).length===2);return t.replace(x,y)}
 pin(before,iv.from,"Failed source");pin(after,iv.to,"Repaired source");
 let f=before;for(const q of iv.groups.filter(x=>x.kind==="replacement")){pin(q.old,q.old_pin,q.name+" old");pin(q.new,q.new_pin,q.name+" new");f=one(f,q.old,q.new,q.name+" forward")}
 for(const q of iv.groups.filter(x=>x.kind==="insertion")){pin(q.text,q.pin,"Helper block");f=one(f,q.anchor,q.text+q.anchor,"Helper insertion")}
 ck("Exact complete forward source transformation",f===after);
 let r=after;for(const q of iv.groups.filter(x=>x.kind==="insertion").reverse())r=one(r,q.text+q.anchor,q.anchor,"Helper removal");
 for(const q of iv.groups.filter(x=>x.kind==="replacement").reverse())r=one(r,q.new,q.old,q.name+" inverse");ck("Exact complete inverse source transformation",r===before);
 for(const t of iv.all_old_types){pin(t.text,t,"Old type "+t.name);ck("Old type before "+t.name,before.slice(t.old_start_character,t.old_start_character+t.text.length)===t.text);ck("Old type after "+t.name,after.slice(t.new_start_character,t.new_start_character+t.text.length)===t.text)}
 ck("Exactly 39 old declarations",iv.all_old_types.length===39);ck("Exactly 17 Nat helpers",a.new_private_nat_helpers.length===17);
 for(const t of a.new_private_nat_helpers){pin(t.text,t,"Nat helper "+t.name);ck("Nat helper exact span "+t.name,after.slice(t.start_character,t.end_character)===t.text);ck("Nat helper contains recorded type "+t.name,t.text.startsWith(t.type));ck("Nat helper isolated from physical context "+t.name,!/ReturningRightCaps|fullRow|capCell|rightFrameAt/.test(t.text))}
 let substitutions=0;for(const q of iv.groups.filter(x=>["late_tail_fibers","phase_eleven_tail_scalar"].includes(x.name))){ck(q.name+" exact closed substitutions",q.old.replaceAll("(by omega)","(by decide)")===q.new);substitutions+=(q.old.match(/\(by omega\)/g)||[]).length}ck("57 closed scalar substitutions",substitutions===57);
 const lines=t=>t.split("\n").filter(x=>/^(import |set_option |#print axioms )/.test(x));ck("Imports options and axiom print order exact",eq(lines(before),lines(after)));
 ck("No forbidden proof escape",!/^\s*(axiom|opaque)\s|\b(sorry|admit|native_decide)\b/m.test(after));
 for(const q of iv.groups.filter(x=>x.kind==="replacement"))ck(q.name+" has no omega",! /\bomega\b/.test(q.new));
 pin(b["ACCEPTED_DEPENDENCIES.json"],di.to,"New dependencies");pin(b["history/source03_ACCEPTED_DEPENDENCIES.json"],di.from,"Old dependencies");
 let restored=JSON.parse(JSON.stringify(d));for(const k of di.changed_roots){ck("New dependency root "+k,eq(d[k],di.new_values[k]));ck("Old dependency root "+k,eq(oldD[k],di.old_values[k]));restored[k]=di.old_values[k]}ck("Complete dependency inverse",eq(restored,oldD));
 const names=Object.keys(d.complete_original_records).sort();ck("Exactly 102 complete originals",names.length===102);ck("Required names exact",eq(names,[...d.required_project_names].sort()));
 for(const n of names)ck("Whole original record "+n,eq(d.complete_original_records[n],m[n]));
 const seen=new Set(),std=new Set();function visit(n){if(!n.startsWith("P196.")){std.add(n);return}if(seen.has(n))return;ck("Dependency supplied "+n,!!m[n]);seen.add(n);for(const v of m[n].imports||[])visit(v)}for(const n of d.direct_imports)visit(n);
 ck("Exact recursive project closure",eq([...seen].sort(),names));ck("Exact standard closure",eq([...std].sort(),[...d.standard_imports].sort()));ck("No pending external or same-cohort imports",d.pending_external_imports.length===0&&d.same_cohort_imports.length===0);ck("Source absent from accepted map",!m[d.module]&&!d.new_source_in_accepted_map);
 const byGit={};for(const v of a.accepted_reference_bodies){const t=b["references/"+v.label+".lean"];pin(t,v,"Accepted reference "+v.label);ck("Original accepted source digest "+v.label,m[v.module]?.source_sha256===v.sha256);byGit[v.git_blob]=t}
 for(const s of a.accepted_spans){const t=byGit[s.source.git_blob];ck("Accepted API span "+s.label,typeof t==="string"&&t.slice(s.start_character,s.end_character)===s.text);pin(s.text,s,"API span "+s.label)}
 ck("Source packet target pin",eq(G.textPin(after),{git_blob:p.source.git_blob,sha256:p.source.sha256,bytes:p.source.bytes}));
 const out={schema:"e8-phase11-source04-root-source-verification-v1",status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",checks,source:G.textPin(after),old_declarations:39,new_nat_helpers:17,closed_scalar_substitutions:57,complete_original_records:102,accepted_reference_bodies:a.accepted_reference_bodies.length,accepted_api_spans:a.accepted_spans.length,native_performance_verified:false};
 store("Phase11Repair04RootSourceVerification",out);return{status:out.status,checks:checks.length,source:out.source};
}