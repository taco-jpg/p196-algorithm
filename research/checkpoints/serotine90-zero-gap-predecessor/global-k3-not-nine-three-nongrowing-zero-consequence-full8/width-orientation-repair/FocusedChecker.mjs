function checkG1ZeroWidthDelta433(I,U){
 const b=r=>I.pool[I.roles[r]].body;
 const old=b("before"),selected=b("after"),delta=JSON.parse(b("delta"));
 const p=delta.pairs[0].stages[0].positions[0];
 const name="global_not_nine_three_nongrowing_zero_consequence";
 const header=s=>{const a=s.indexOf("theorem "+name);return s.slice(a,s.indexOf(" := by",a));};
 const checks=[
 {name:"recovered-width-field",pass:b("entry").includes("incoming_width : W + 1 = L")},
 {name:"sole-reversible-width-rewrite",pass:delta.pairs.length===1&&delta.pairs[0].stages.length===1&&delta.pairs[0].stages[0].positions.length===1&&p.removed==="    rw [hIncomingWidth]\n"&&p.inserted==="    rw [← hIncomingWidth]\n"&&old.slice(p.offset,p.offset+p.removed.length)===p.removed&&selected===old.slice(0,p.offset)+p.inserted+old.slice(p.offset+p.removed.length)&&old===selected.slice(0,p.offset)+p.removed+selected.slice(p.offset+p.inserted.length)},
 {name:"public-type-and-audit-unchanged",pass:header(old)===header(selected)&&old.slice(0,old.indexOf("theorem "+name))===selected.slice(0,selected.indexOf("theorem "+name))&&U.rawIdentity(U.utf8Encode(b("audit"),33554432)).computed_git_blob==="e3cc1a057f1f2d7bc6826d5f8c41fc849fb80cd5"}
 ];
 return{schema:"p196-g1-zero-width-focused-checks433-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_DELTA":"FAIL",checks,count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),original78_replayed:false,native:0};
}