function checkAcceptanceLexicalOrder(beforeRaw,afterRaw,guardRaw){
  const before=JSON.parse(beforeRaw),after=JSON.parse(afterRaw),checks=[];
  function check(name,pass){checks.push({name,pass:!!pass});}
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pythonLexical(a,b){
    const x=Array.from(a,c=>c.codePointAt(0)),y=Array.from(b,c=>c.codePointAt(0));
    for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];
    return x.length-y.length;
  }
  const oldRows=before.acceptance_files,newRows=after.acceptance_files;
  const oldPaths=oldRows.map(r=>r.path),newPaths=newRows.map(r=>r.path);
  const pythonPaths=Array.from(new Set(oldPaths)).sort(pythonLexical);
  const jsPaths=oldPaths.slice().sort();
  const byPath=new Map(oldRows.map(r=>[r.path,r]));
  check("exact_existing_151_records",oldRows.length===151&&newRows.length===151);
  check("both_path_lists_unique",new Set(oldPaths).size===151&&new Set(newPaths).size===151);
  check("all_paths_ASCII",oldPaths.concat(newPaths).every(p=>Array.from(p).every(c=>c.codePointAt(0)<=127)));
  check("unchanged_Python_guard_requires_unique_lexical_order",guardRaw.includes('assert [row["path"] for row in expected_acceptances]==sorted({row["path"] for row in expected_acceptances})'));
  check("original_constructor_output_reproduces_order_failure",!eq(oldPaths,pythonPaths));
  check("default_JavaScript_order_equals_Python_codepoint_order",eq(jsPaths,pythonPaths));
  check("corrected_constructor_output_matches_both_orders",eq(newPaths,jsPaths)&&eq(newPaths,pythonPaths));
  check("every_complete_acceptance_record_literal",newRows.every(r=>byPath.has(r.path)&&eq(r,byPath.get(r.path))));
  const changed=oldPaths.flatMap((path,index)=>path===newPaths[index]?[]:[{index,before:path,after:newPaths[index]}]);
  check("only_four_contiguous_positions_changed",eq(changed.map(r=>r.index),[72,73,74,75]));
  const oldRest={...before},newRest={...after};delete oldRest.acceptance_files;delete newRest.acceptance_files;
  check("all_other_inventory_fields_literal",eq(oldRest,newRest));
  check("checkout_paths_literal",eq(before.checkout_paths,after.checkout_paths));
  check("all_375_checkout_paths_retained",after.checkout_paths.length===375);
  return {schema:"P196_C438_ACCEPTANCE_LEXICAL_ORDER_CHECK_V1",status:checks.every(r=>r.pass)?"PASS":"FAIL",
    checks,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,
    original_constructor_order_matches_Python:false,corrected_constructor_order_matches_Python:eq(newPaths,pythonPaths),
    acceptance_records:151,changed_positions:changed,python_executions:0,native_executions:0,
    scope:"Fresh narrow metadata ordering check; codepoint comparison models Python string ordering. ASCII paths also make JavaScript default UTF16 ordering identical. No prior checker or runtime guard is executed."};
}
