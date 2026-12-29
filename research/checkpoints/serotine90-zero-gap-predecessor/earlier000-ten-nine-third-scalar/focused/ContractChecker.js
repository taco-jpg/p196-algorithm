function checkScalar000Contracts(input) {
 const norm=s=>s.replace(/\s+/g,"");
 const checks=[];
 const names=["third_profile_bounds","four_output_profile","four_output_bounds","after_two_small_prefix_exclusions"];
 const calls=["a b c d x y z hP","a b c d x y z hP ha","a b c d x y z hP ha","a b c d x y z hP hn2 hn3"];
 const examples=[...input.audit.matchAll(/example([\s\S]*?)\s*:=\s*([\s\S]*?)(?=\n\nexample|\n\n#print)/g)];
 checks.push({name:"Four complete audit examples",pass:examples.length===4});
 for(let i=0;i<names.length;i++){
  const tag="theorem "+names[i];
  const start=input.source.indexOf(tag);
  const end=input.source.indexOf(" := by",start);
  const head=input.source.slice(start+tag.length,end);
  checks.push({name:"Exact complete contract "+names[i],pass:start>=0&&end>start&&norm(head)===norm(examples[i]?.[1]||"")&&norm(examples[i]?.[2]||"")===norm(names[i]+" "+calls[i])});
 }
 return {status:checks.every(c=>c.pass)?"PASS_FOCUSED_CONTRACTS_ONLY":"FAIL",checks,native:false};
}
