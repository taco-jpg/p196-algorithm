function focusedRepairCheck(oldSource,currentSource,replacements) {
  const check=(condition,name)=>{if(!condition)throw Error(name);return {name,status:"PASS"};}, checks=[];
  let forward=oldSource,reverse=currentSource;
  for (const h of replacements) {
    checks.push(check(forward.split(h.old).length===2,"unique old hunk: "+h.site));
    checks.push(check(reverse.split(h.current).length===2,"unique current hunk: "+h.site));
    forward=forward.replace(h.old,h.current);reverse=reverse.replace(h.current,h.old);
  }
  checks.push(check(forward===currentSource,"complete forward source identity"));
  checks.push(check(reverse===oldSource,"complete reverse source identity"));
  const commands=s=>s.split("\n").filter(l=>/^(import|namespace|open|set_option|#print axioms|end )/.test(l));
  checks.push(check(JSON.stringify(commands(oldSource))===JSON.stringify(commands(currentSource)),"imports namespaces options and printed endpoints unchanged"));
  const headers=s=>[...s.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure)\s+[\s\S]*?(?=\s*:=|\s+where)/gm)].map(m=>m[0]);
  const before=headers(oldSource),after=headers(currentSource);
  checks.push(check(JSON.stringify(before)===JSON.stringify(after),"every declaration header byte-identical"));
  checks.push(check(!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b/m.test(currentSource),"no forbidden proof tokens"));
  return {checks,headers:before.length,hunks:replacements.length};
}
