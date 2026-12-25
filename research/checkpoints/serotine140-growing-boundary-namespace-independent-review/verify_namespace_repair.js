function reviewBoundaryNamespace(input,U,gitBlob){
 const checks=[],check=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b,U)};};
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob_sha1||a.git_blob)===(b.git_blob_sha1||b.git_blob);
 const {cfg,source,audit,baseline_source,baseline_audit,prior_review,foundation}=input;
 const old=baseline_source.content,s=source.content,a=audit.content,p=prior_review.parsed;
 const before="have h := iterPairs_admissible q L 1 ha",after="have h := CarryHistory.iterPairs_admissible q L 1 ha";
 check("baseline source matches authentic reviewed provider identity",samePin(pin(old),p.source));
 check("baseline audit matches authentic reviewed provider identity",samePin(pin(baseline_audit.content),p.audit));
 check("current source exact supplied identity",samePin(pin(s),{bytes:4946,sha256:"4e06c9a4c124b9d02cd229740cb0ada4c3b9f8f57548b5004754e4ecbe5724b1",git_blob_sha1:"709a3b192773596e9d3c37dd8e95374de5b31ffa"}));
 check("current audit exact original779-byte identity",samePin(pin(a),{bytes:779,sha256:"b5423dd6290e1e73d3a676fafe33d1c02b4e5dac9697328e0f669611db7503fa",git_blob_sha1:"fd5ff83ae4778a46b6dae8a0e0b25a70b6e673e8"}));
 check("current source and audit paired snapshot exact",source.commit===cfg.pair&&audit.commit===cfg.pair);
 check("unique old unqualified call",old.indexOf(before)>=0&&old.indexOf(before)===old.lastIndexOf(before));
 check("unique new qualified call",s.indexOf(after)>=0&&s.indexOf(after)===s.lastIndexOf(after));
 check("whole single-reference forward transformation exact",old.replace(before,after)===s);
 check("whole single-reference inverse transformation exact",s.replace(after,before)===old);
 check("exact13-byte namespace insertion only",pin(s).bytes-pin(old).bytes===13);
 check("audit full body byte-identical",a===baseline_audit.content);
 check("source imports unchanged",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(old.match(/^import .+$/gm)));
 check("only Foundation imported",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 check("all source opens unchanged",JSON.stringify(s.match(/^open .+$/gm))===JSON.stringify(old.match(/^open .+$/gm)));
 check("all source options unchanged",JSON.stringify(s.match(/^set_option .+$/gm))===JSON.stringify(old.match(/^set_option .+$/gm)));
 check("all audit options unchanged",JSON.stringify(a.match(/^set_option .+$/gm))===JSON.stringify(baseline_audit.content.match(/^set_option .+$/gm)));
 const names=[...s.matchAll(/^(private )?theorem (\w+)/gm)].map(m=>({name:m[2],private:!!m[1],index:m.index,header:m[0]}));
 const oldNames=[...old.matchAll(/^(private )?theorem (\w+)/gm)].map(m=>({name:m[2],private:!!m[1],index:m.index,header:m[0]}));
 check("all nine declaration names and visibility unchanged",names.length===9&&JSON.stringify(names.map(x=>[x.name,x.private]))===JSON.stringify(oldNames.map(x=>[x.name,x.private])));
 const block=(t,x,all)=>{const i=all.indexOf(x);let end=i+1<all.length?all[i+1].index:t.indexOf("\n#print axioms",x.index);return t.slice(x.index,end).trimEnd()+"\n";};
 for(const n of names.filter(x=>x.private)){const o=oldNames.find(x=>x.name===n.name);check("private helper unchanged "+n.name,block(s,n,names)===block(old,o,oldNames));}
 const pub=names.find(x=>!x.private),opub=oldNames.find(x=>!x.private);
 const raw=s.slice(pub.index+pub.header.length,s.indexOf(":=",pub.index));
 const rawOld=old.slice(opub.index+opub.header.length,old.indexOf(":=",opub.index));
 const ae=/^example\b/m.exec(a),rawAudit=a.slice(ae.index+ae[0].length,a.indexOf(":=",ae.index));
 check("complete public type unchanged",raw===rawOld);
 check("complete imported type byte-identical",raw===rawAudit);
 check("genuine prior full public type preserved",p.full_public_type.trim()===raw.trim());
 const fqn=cfg.module+"."+pub.name;
 check("single public endpoint matches prior review",p.endpoints.length===1&&p.endpoints[0]===fqn);
 const proof=a.slice(a.indexOf(":=",ae.index)+2,a.indexOf("\n#print axioms",ae.index)).replace(/^\s*by\s+exact\s+/,"").trim().split(/\s+/);
 check("audit exact nine-argument application",JSON.stringify(proof)===JSON.stringify([fqn,"q","L","ha","hc","k","hk","hq","hl","hu"]));
 check("source axiom command exact",JSON.stringify(s.match(/^#print axioms .+$/gm))===JSON.stringify(["#print axioms "+fqn]));
 check("audit axiom command exact",JSON.stringify(a.match(/^#print axioms .+$/gm))===JSON.stringify(["#print axioms "+fqn]));
 const ft=foundation.content,start=ft.indexOf("namespace CarryHistory\n"),end=ft.indexOf("end CarryHistory",start),decl=ft.indexOf("theorem iterPairs_admissible",start);
 const declaration="theorem iterPairs_admissible (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) :\n    Admissible (iterPairs q L k).1 (iterPairs q L k).2";
 check("actual Foundation full source identity",samePin(pin(ft),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob_sha1:"8a865176625283648a8a20dd2411ed77670eb0a2"}));
 check("actual iterPairs_admissible belongs to CarryHistory",start>=0&&decl>start&&end>decl);
 check("actual provider theorem exact argument and result type",ft.slice(decl,decl+declaration.length)===declaration);
 check("qualified call supplies same q L1 ha",s.includes("have h := CarryHistory.iterPairs_admissible q L 1 ha\n    change Admissible (nextWidth q L) (nextColumns q L) at h"));
 check("genuine prior source review retained status",p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.checks_failed===0&&p.blockers.length===0);
 check("no holes new axioms unsafe or native evaluation",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|opaque)\s|^#(?:eval|reduce)\b/m.test(s));
 check("induction and mathematical body unchanged after inverse",s.replace(after,before).slice(old.indexOf("theorem "+pub.name))===old.slice(old.indexOf("theorem "+pub.name)));
 return{schema:"p196-independent-incremental-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,
 endpoint:fqn,full_public_type:raw.trim(),raw_full_type:raw,type_identity:{raw:pin(raw),trimmed:pin(raw.trim())},
 delta:{before,after,offset:old.indexOf(before),inserted_bytes:13,whole_forward:true,whole_inverse:true},
 foundation_namespace:{start_line:ft.slice(0,start).split("\n").length,end_line:ft.slice(0,end).split("\n").length,theorem_line:ft.slice(0,decl).split("\n").length,declaration},
 native_calls:0};
}
