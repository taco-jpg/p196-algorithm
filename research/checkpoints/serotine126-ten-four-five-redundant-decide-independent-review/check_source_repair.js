function checkRedundantDecideRepair(I,U){
"use strict";
const checks=[],C=(id,passed,evidence)=>checks.push({id,status:passed?"PASS":"FAIL",evidence});
const H=s=>{const h=U.pin(s);return{bytes:h.bytes,sha256:h.sha256,git_blob:h.git_blob_sha1};};
const pinok=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const declarations=t=>Array.from(t.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_']+)/gm)).map((m,i,a)=>{
 const end=a[i+1]?.index??t.length,s=t.slice(m.index,end),cut=s.search(/^#print axioms|^end\s+/m),whole=cut<0?s:s.slice(0,cut),at=whole.indexOf(":=");
 return{name:m[3],private:!!m[1],kind:m[2],whole,header:whole.slice(0,at),raw:whole.slice(m[0].length,at),body:whole.slice(at+2)};
});
const balanced=t=>{const stack=[],a="([{",b=")]}";for(const c of t){if(a.includes(c))stack.push(c);else if(b.includes(c)){if(stack.pop()!==a[b.indexOf(c)])return false;}}return stack.length===0;};
const callerNames=raw=>{let i=0,ans=[];while(i<raw.length){while(i<raw.length&&/\s/.test(raw[i]))i++;if(raw[i]!=="(")break;const st=++i;let dep=1;while(i<raw.length&&dep){if(raw[i]==="(")dep++;else if(raw[i]===")")dep--;i++;}const z=raw.slice(st,i-1);ans.push(...z.slice(0,z.indexOf(":")).trim().split(/\s+/));}return ans;};
const old=I.baseline.source.content,cur=I.source.content,audit=I.audit.content,prior=JSON.parse(I.baseline.peer.content);
const before=declarations(old),after=declarations(cur),names=after.map(x=>x.name);
const module="P196.Actual196NongrowthAdjacency.TenFourFiveAffineIncomingProfile";
const endpoint=module+".actual196_ten_four_five_affine_incoming_profile";
for(const [label,r] of Object.entries({source:I.source,audit:I.audit,baseline_source:I.baseline.source,baseline_audit:I.baseline.audit,baseline_peer:I.baseline.peer})){
 C("complete_pin."+label,pinok(r.content,r.pin),{commit:r.commit,path:r.path,...H(r.content)});
}
C("current_pair",I.source.commit==="2e659479acbd32ef7e75045cfe2ab7c2d1f1b318"&&I.audit.commit===I.source.commit,I.source.commit);
C("baseline_pair",I.baseline.source.commit==="ba06d35439e541c9f93c1344960830221da1a52b"&&I.baseline.audit.commit===I.baseline.source.commit,I.baseline.source.commit);
C("baseline_genuine",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit===I.baseline.source.commit&&prior.checks_failed===0,{commit:I.baseline.peer.commit,checks_passed:prior.checks_passed});
C("baseline_genuine_source",pinok(old,prior.source)&&prior.source.commit===I.baseline.source.commit,prior.source);
C("baseline_genuine_audit",pinok(I.baseline.audit.content,prior.audit)&&prior.audit.commit===I.baseline.audit.commit,prior.audit);
C("source_exact_current_pin",pinok(cur,{bytes:17524,sha256:"b0a09a80b89ec48845b7fff6a0bd803f3f5ab40bcdb7cc19a80565981c2d8d67",git_blob:"6daf1843604d4f3248c3bbe9e98d0b8154258b80"}),H(cur));
C("audit_exact_current_pin",pinok(audit,{bytes:2916,sha256:"c85742c4b8aa9c98fbcc52dbda883fba23a4f0f14c8d699ffd742d514e875272",git_blob:"6dc90ed6456e5595ba9f818b0d5a504b297b0fdd"}),H(audit));
const lines=old.split("\n"),deleted=[234,249,254,259],skip=new Set(deleted.map(n=>n-1));
const removed=deleted.map(n=>({old_line:n,text:lines[n-1]+"\n",preceding:lines[n-2]+"\n"}));
for(const item of removed)C("measured_line."+item.old_line,/^\s+decide\n$/.test(item.text)&&/^\s+rw \[(hp1,hl1|hp2,hl2)\]\n$/.test(item.preceding),item);
C("exact_four_line_forward",lines.filter((_,i)=>!skip.has(i)).join("\n")===cur,{deleted_old_lines:deleted});
C("exact_minus50_bytes",H(old).bytes-H(cur).bytes===50&&removed.map(x=>x.text.length).reduce((a,b)=>a+b,0)===50,{old:H(old).bytes,current:H(cur).bytes});
C("audit_whole_unchanged",audit===I.baseline.audit.content,H(audit));
C("declaration_count",before.length===17&&after.length===17,{before:before.length,after:after.length});
C("declaration_order",eq(before.map(x=>({name:x.name,kind:x.kind,private:x.private})),after.map(x=>({name:x.name,kind:x.kind,private:x.private}))),names);
for(let i=0;i<after.length;i++){
 const a=after[i],b=before[i];
 C("header_unchanged."+a.name,a.header===b.header,H(a.header));
 C("header_balanced."+a.name,balanced(a.header),{static_delimiter_scan_only:true});
 if(a.name!=="growing_ten_four_five")C("whole_declaration_unchanged."+a.name,a.whole===b.whole,H(a.whole));
}
const changed=after.filter((d,i)=>d.whole!==before[i].whole);
C("sole_changed_declaration",changed.length===1&&changed[0].name==="growing_ten_four_five",changed.map(d=>d.name));
const b=before.find(x=>x.name==="growing_ten_four_five"),a=after.find(x=>x.name===b.name);
C("complete_frame_forward",old.replace(b.whole,a.whole)===cur,{before:H(b.whole),after:H(a.whole)});
C("complete_frame_inverse",cur.replace(a.whole,b.whole)===old,{old_source:H(old),current_source:H(cur)});
C("private_body_only",a.private===true&&a.raw===b.raw&&a.body!==b.body,H(a.raw));
C("arithmetic_claims_unchanged",["have hl2 : carry p 2 = 1 := by","have hl3 : carry p 3 = 0 := by","have hl3 : carry p 3 = 1 := by"].every(s=>a.body.includes(s)&&a.body.split(s).length===b.body.split(s).length),"same low2/low3 carry statements in all three branches");
C("rewrite_lines_unchanged",eq(a.body.split("\n").filter(x=>/^\s*rw /.test(x)),b.body.split("\n").filter(x=>/^\s*rw /.test(x))),a.body.split("\n").filter(x=>/^\s*rw /.test(x)));
C("branch_returns_unchanged",eq(a.body.split("\n").filter(x=>/^\s*exact Or\./.test(x)),b.body.split("\n").filter(x=>/^\s*exact Or\./.test(x))),a.body.split("\n").filter(x=>/^\s*exact Or\./.test(x)));
C("source_imports_options_footer_unchanged",eq(cur.split("\n").filter(x=>/^(import |set_option |namespace |open |end |#print)/.test(x)),old.split("\n").filter(x=>/^(import |set_option |namespace |open |end |#print)/.test(x))),cur.split("\n").filter(x=>/^(import |set_option |#print)/.test(x)));
C("foundation_only",eq([...cur.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]),"Foundation only");
C("no_holes_or_extra_axioms",!/\b(sorry|admit|unsafe|native_decide|run_tac|axiom)\b/.test(cur),"static source scan");
const pub=after.filter(x=>!x.private),examples=[...audit.matchAll(/^example\b/gm)];
C("full1_inventory",pub.length===1&&pub[0].name===endpoint.split(".").at(-1)&&examples.length===1,{public:pub.map(x=>x.name),examples:examples.length});
const raw=pub[0].raw,am=examples[0],end=audit.indexOf(":=",am.index+am[0].length),araw=audit.slice(am.index+am[0].length,end);
C("literal_raw_audit",raw===araw,H(raw));
C("literal_trimmed_audit",raw.trim()===araw.trim(),H(raw.trim()));
C("raw2368_trim2362",H(raw).bytes===2368&&H(raw.trim()).bytes===2362,{raw:H(raw),trimmed:H(raw.trim())});
C("audit_header_balanced",balanced(araw),{static_scan:true});
const args=["k","W","a","c","d","hk","hcanon","hW","hab","hcb","h0","h1","h2"];
C("thirteen_caller_order",eq(callerNames(raw),args)&&eq(callerNames(araw),args),args);
C("exact_audit_application",audit.slice(end+2).startsWith(" by\n  exact "+endpoint+"\n    "+args.join(" ")+"\n"),endpoint);
for(const f of ["full_public_types","full_expanded_types"])C("prior_map."+f,prior[f][endpoint]===raw.trim(),H(prior[f][endpoint]));
for(const f of ["raw_public_types","raw_expanded_types"])C("prior_map."+f,prior[f][endpoint]===raw,H(prior[f][endpoint]));
C("prior_arguments",eq(prior.argument_order[endpoint],args)&&prior.explicit_argument_counts[endpoint]===13,prior.argument_order[endpoint]);
C("prior_native_pending",prior.native_acceptance===false&&prior.lean_parser_execution===false,"historical source/API approval is not native or parser evidence");
for(const role of ["source","audit"]){
 const rec=I[role],e=I.pair_directory.find(x=>x.name===rec.path.split("/").at(-1));
 C("current_path."+role,!!e&&e.sha===H(rec.content).git_blob&&e.size===H(rec.content).bytes,{commit:rec.commit,path:rec.path,entry:e?{sha:e.sha,size:e.size}:null});
}
const failed=checks.filter(x=>x.status==="FAIL");
return{schema:"p196-r126-ten-four-redundant-decide-static-review-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed_checks:failed,
 exact_delta:{removed,byte_delta:-50,complete_before:b.whole,complete_after:a.whole,source_before:H(old),source_after:H(cur),audit_unchanged:H(audit)},
 api:{module,endpoints:[endpoint],explicit_imported_types:1,full_public_types:{[endpoint]:raw.trim()},full_expanded_types:{[endpoint]:araw.trim()},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:araw},argument_order:{[endpoint]:args},explicit_argument_counts:{[endpoint]:13},direct_imports:["P196.Foundations.LychrelDigitSums"]},
 declarations:after.map(d=>({name:d.name,private:d.private,kind:d.kind,pin:H(d.whole),header_pin:H(d.header)})),
 native_acceptance:false,lean_parser_execution:false,scalar_census_invocations:0,accepted_proof_reexecutions:0};
}
