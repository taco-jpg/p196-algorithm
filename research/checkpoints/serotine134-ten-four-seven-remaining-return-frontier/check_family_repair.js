function checkFamilyRepair(I,B,APIs,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1,check=(id,p)=>rows.push({id,passed:!!p});
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s|\\()","m").exec(s);if(!m)throw Error("Declaration "+n);const t=s.slice(m.index),e=/\n(?:(?:private )?(?:theorem|def) |end |#print axioms )/.exec(t);let d=e?t.slice(0,e.index):t;const q=d.lastIndexOf("\n/--");if(q>=0)d=d.slice(0,q);return d.trimEnd();}
 function raw(s,n){const d=decl(s,n);return d.slice(d.indexOf(n)+n.length,d.indexOf(":= by"));}
 function args(t){const out=[];let i=0;while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Argument");let j=i+1,d=1;while(j<t.length&&d){if(t[j]==="(")d++;if(t[j]===")")d--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
 function examples(s){return [...s.matchAll(/^example(?=\s)/gm)].map((m,i,a)=>{let b=s.slice(m.index,i+1<a.length?a[i+1].index:undefined);b=b.split("\n#print ")[0];const e=b.indexOf(":= by");return {raw:b.slice(7,e),call:b.slice(e+5).trim().replace(/^exact\s+/,"").split(/\s+/)};});}
 const R=JSON.parse(B.repair),f=R.frame;
 check("repair/actual-three-modules",R.modules.length===3);
 check("repair/current-pending",R.status==="SOURCE_ONLY_UNCOMPILED"&&R.native_acceptance===false&&R.independent_review_pending===true);
 check("repair/one-private-name",f.declaration==="two_eleven_growing_second_scalar"&&f.occurrences_per_source===1);
 check("repair/full-before-pin",eq(H(f.before),f.before_pin));check("repair/full-after-pin",eq(H(f.after),f.after_pin));
 check("repair/exact79-added",H(f.after).bytes-H(f.before).bytes===79);
 check("repair/explicit-binary-split",f.after===f.before.replace("  constructor <;> omega","  have haCases : a = 0 ∨ a = 1 := by omega\n  rcases haCases with rfl | rfl <;> constructor <;> omega"));
 check("repair/unchanged-scalar-type",f.before.slice(0,f.before.indexOf(":= by"))===f.after.slice(0,f.after.indexOf(":= by")));
 const config=[
 ["Task52b","original-parentB","current-parentB","original-auditB","current-auditB",3,[290,3843,13440],[14,13,9]],
 ["Task52c","parentC","current-parentC","original-auditC","current-auditC",2,[3815,18676],[11,9]],
 ["Task52d","previous-source","source","audit","audit",5,[277,1345,4534,3716,29738],[13,11,11,9,9]]
 ];
 for(const [k,ok,nk,ak,ck,num,lens,callers]of config){
  const m=R.modules.find(x=>x.key===k),a=B[ok],s=B[nk],u=B[ak],A=APIs[k],names=[...a.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1]),pub=[...a.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),ex=examples(u);
  check(k+"/whole-before-pin",eq(H(a),m.original_source));check(k+"/whole-after-pin",eq(H(s),m.current_source));check(k+"/whole-audit-pin",eq(H(u),m.audit));
  check(k+"/exact-one-before",count(a,f.before)===1);check(k+"/exact-one-after",count(s,f.after)===1);
  check(k+"/whole-forward",a.replace(f.before,f.after)===s);check(k+"/whole-inverse",s.replace(f.after,f.before)===a);
  check(k+"/original-audit-literal",B[ck]===u);
  check(k+"/source-actual-origin",I.references[nk].commit===I.source_core&&A.source_origin===I.source_core&&A.source_origin_commit===I.source_core&&A.reviewed_commit===I.source_core);
  check(k+"/source-actual-path",A.source_origin_path===I.references[nk].path&&m.current_source_path===I.references[nk].path);
  check(k+"/audit-original-origin",A.audit_origin===I.references[ak].commit&&A.audit_origin_commit===I.references[ak].commit&&A.audit_origin===m.original_audit_origin);
  check(k+"/audit-original-path",A.audit_origin_path===I.references[ak].path&&A.audit_origin_path===m.original_audit_path);
  check(k+"/api-source-pin",["bytes","sha256","git_blob"].every(x=>A.source[x]===H(s)[x]));
  check(k+"/api-audit-pin",["bytes","sha256","git_blob"].every(x=>A.audit[x]===H(u)[x]));
  check(k+"/full-counts",pub.length===num&&A.full_endpoint_count===num&&A.full_type_count===num&&typeof A.explicit_imported_types==="number"&&A.explicit_imported_types===num);
  check(k+"/whole-declaration-count",names.length===m.whole_declarations&&names.length-1===m.unchanged_whole_declarations);
  check(k+"/declaration-names-literal",eq(names,[...s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)].map(x=>x[1])));
  for(const n of names){const da=decl(a,n),ds=decl(s,n);check(k+"/header/"+n,da.slice(0,da.indexOf(":="))===ds.slice(0,ds.indexOf(":=")));if(n!==f.declaration)check(k+"/whole-literal/"+n,da===ds);}
  for(const re of [/^import .+$/gm,/^set_option .+$/gm,/^#print axioms .+$/gm])check(k+"/literal-directive/"+re,eq(a.match(re),s.match(re)));
  const eps=pub.map(n=>m.module+"."+n);
  for(const field of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])check(k+"/full-keyset/"+field,eq(Object.keys(A[field]).sort(),eps.slice().sort()));
  check(k+"/examples-complete",ex.length===num);
  for(let i=0;i<pub.length;i++){const n=pub[i],ep=eps[i],r=raw(s,n),ar=args(r);
   check(k+"/raw-public/"+n,A.raw_public_types[ep]===r&&raw(a,n)===r);
   check(k+"/raw-expanded/"+n,A.raw_expanded_types[ep]===r&&ex[i].raw===r);
   check(k+"/full-maps/"+n,A.full_public_types[ep]===r.trim()&&A.full_expanded_types[ep]===r.trim());
   check(k+"/exact-bytes/"+n,H(r).bytes===lens[i]);
   check(k+"/argument-order/"+n,eq(A.argument_order[ep],ar)&&eq(ex[i].call,[ep,...ar]));
   check(k+"/caller-count/"+n,A.explicit_argument_counts[ep]===callers[i]&&ar.length===callers[i]);
  }
  check(k+"/no-native-promotion",A.native_acceptance===false&&A.independent_review_pending===true&&A.observed_axioms===null);
 }
 for(const k of ["old_suite_executions","scalar_enumerations","original_requests","archive_requests","opaque_body_reads","native_processes","ref_updates","workflow_changes"])check("repair/zero-"+k,R[k]===0);
 return {schema:"p196-task52-family-current-repair-checks-v1",source_core:I.source_core,checks_total:rows.length,checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,scope:"Whole-source reversible proof-only repair, unchanged declarations, exact original audits and complete current API bindings; no arithmetic enumeration or native execution."};
}
