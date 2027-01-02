function reviewPaddingCompleteAPI(A,I,H) {
 const checks=[],ok=(name,b)=>{checks.push({name,passed:!!b});if(!b)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sameId=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const all=[A.author,...A.sources.flatMap(s=>[s,s.driver]),...A.leaves,...A.project_owners,...A.std_owners,...A.actual_parent_receipts];
 for(const [i,r]of all.entries())ok("complete record identity "+i,sameId(H(r.text),r.identity));
 const owners=new Map([...A.project_owners,...A.std_owners].map(r=>[r.identity.git_blob,r]));
 for(const [kind,cs]of [["project",A.project_contracts],["standard",A.std_contracts]])for(const c of cs){
  const owner=owners.get(c.owner.git_blob);
  ok(kind+" contract owner "+c.name,!!owner&&sameId(owner.identity,c.owner));
  ok(kind+" exact captured declaration "+c.name,sameId(H(c.text),c.identity)&&owner.text.split("\n").slice(c.start_line-1).join("\n").startsWith(c.text));
 }
 const union=JSON.parse(A.leaves.find(r=>r.role==="copied_provider_union").text);
 ok("minimal sixteen exact copied owners",union.providers.length===16&&A.project_owners.length===16&&union.providers.every(p=>owners.has(p.source.git_blob)));
 const modules=new Set(A.project_owners.map(o=>o.module));
 for(const o of A.project_owners)ok("closed copied project import "+o.module,eq(o.imports,[...o.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]))&&o.imports.every(m=>!m.startsWith("P196.")||modules.has(m)));
 for(const s of A.sources){
  const meta=I.sources[s.role],ds=s.driver.text;
  ok(s.role+" exact indexed source and driver",sameId(s.identity,meta.source)&&sameId(s.driver.identity,meta.driver)&&s.module===meta.module);
  ok(s.role+" exact sole import",eq([...s.text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),meta.imports)&&meta.imports.length===1&&meta.imports[0]==="P196.OriginalCountObserver.HistoryTenBadSafeAncestry");
  ok(s.role+" literal imported source",eq([...ds.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[s.module]));
  ok(s.role+" exact single source namespace",eq(s.text.match(/^namespace .*$/gm),["namespace "+s.module])&&eq(s.text.match(/^end .*$/gm),["end "+s.module]));
  ok(s.role+" resolved full inline audit names",eq([...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:s.module+"."+x[1]),meta.inline_audit_names));
  ok(s.role+" full imported namespace audit names",eq([...ds.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),meta.imported_audit_names));
  for(const header of meta.public_types){
   const name=header.match(/^theorem (\S+)/)[1];
   const extract=t=>{const start=t.indexOf("theorem "+name);return start<0?"":t.slice(start,t.indexOf(":=",start)).trim();};
   ok(s.role+" source complete public type "+name,extract(s.text)===header);
   ok(s.role+" imported complete public type "+name,extract(ds)===header);
   const start=ds.indexOf("theorem "+name),end=ds.indexOf("\n\n",start);
   ok(s.role+" imported exact original theorem "+name,ds.slice(start,end).includes(s.module+"."+name));
  }
  ok(s.role+" no proof escape or source execution",![s.text,ds].some(t=>/\b(?:sorry|sorryAx|admit|native_decide|run_cmd|run_elab|implemented_by|unsafe)\b|^\s*(?:axiom|opaque)\b|^\s*#(?:eval|reduce)\b/m.test(t)));
  ok(s.role+" accurately unentered",meta.native_entries===0&&meta.status==="SOURCE_ONLY_UNREVIEWED_NATIVE_PENDING");
 }
 for(const [i,r]of A.actual_parent_receipts.entries()){
  const d=JSON.parse(r.text),o=owners.get(d.source.git_blob);
  ok("accepted exact parent source "+i,!!o&&o.text===d.exact_source_utf8&&sameId(o.identity,d.source));
  ok("reuse original three-stage parent PASS "+i,d.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&d.verification_status===d.status&&d.invocations===1&&Object.values(d.stages).every(s=>s.exit_code===0&&!s.wall_timeout));
 }
 ok("scope retains singleton open",I.statuses.singleton==="OPEN"&&I.statuses.literal196==="NO_CLAIM");
 return {schema:"ROOT361_PADDING_COMPLETE_API_REVIEW_V1",passed:true,check_count:checks.length,checks,source_count:2,full_types:10,inline_audits:10,imported_audits:10,native_entries:0,claim:"Source review only; actual Lean compiler, official same-object kernel and imported audits remain required.",p196:"OPEN"};
}