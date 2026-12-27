function verifyNative311PrivateBinderRepair(input) {
  const U = Function(input.utility_factory)();
  const checks = [];
  function ok(name, value) { if (!value) throw new Error(name); checks.push({name, pass:true}); }
  function ident(raw) { return U.rawIdentity(U.utf8Encode(raw)); }
  function same(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
  const old=input.baseline, now=input.source, audit=input.audit, out=input.stdout, inv=input.inverse;
  ok("baseline exact Git", ident(old).computed_git_blob === "33b56d8917311374d2ce15a77902f8bb61eccda6");
  ok("successor exact Git", ident(now).computed_git_blob === "829795348d9a806c05d88c48f8745f137b978ae3");
  ok("full audit exact Git", ident(audit).computed_git_blob === "46c5a0a2f6738f27bb4b08b600b502f42fb3bfde");
  ok("actual diagnostic exact Git", ident(out).computed_git_blob === "9bb038126da8eaa5b6d5d79e37551404ed2f83eb");
  ok("actual diagnostic size SHA", ident(out).bytes===779 && ident(out).sha256==="6c6fdde0e3a9ec3e2c1b2ade845e49f234c241449bfb79f57f36546c84c8c2c1");
  ok("three byte delta",ident(old).bytes===7604 && ident(now).bytes===7607);
  ok("complete inverse endpoints",inv.before.raw===old && inv.after.raw===now);
  ok("exact inverse endpoint identities",same(ident(old),inv.before.identity)&&same(ident(now),inv.after.identity));
  const names=["nongrowing_zero_one_three","nongrowing_one_one_seven","nongrowing_one_zero_seven"];
  ok("only three named private sites",inv.stages.length===3 && same(inv.stages.map(x=>x.declaration),names));
  let work=old;
  for (let i=0;i<3;i++) {
    const s=inv.stages[i],p=s.position_utf16;
    ok("stage "+i+" before identity",same(ident(work),s.before));
    ok("stage "+i+" exact binder replacement",s.old==="hx"&&s.replacement==="_hx"&&work.slice(p,p+2)==="hx");
    ok("stage "+i+" byte offset",U.utf8Encode(work.slice(0,p)).length===s.position_utf8);
    const decl=work.lastIndexOf("private theorem ",p);
    ok("stage "+i+" private header site",work.slice(decl).startsWith("private theorem "+names[i]+"\n")&&p<work.indexOf(":= by",decl));
    work=work.slice(0,p)+s.replacement+work.slice(p+s.old.length);
    ok("stage "+i+" after identity",same(ident(work),s.after));
  }
  ok("forward entire source",work===now);
  for (let i=2;i>=0;i--) {
    const s=inv.stages[i],p=s.position_utf16;
    ok("inverse "+i+" matched replacement",work.slice(p,p+3)==="_hx");
    work=work.slice(0,p)+s.old+work.slice(p+s.replacement.length);
  }
  ok("inverse entire source",work===old);
  ok("only literal three binder renames",old.replaceAll("(x r : Nat) (hx : x ≤ 18) (hr : r ≤ 1)","(x r : Nat) (_hx : x ≤ 18) (hr : r ≤ 1)")===now);
  ok("no proof tactic changes",now.replaceAll("(x r : Nat) (_hx : x ≤ 18) (hr : r ≤ 1)","(x r : Nat) (hx : x ≤ 18) (hr : r ≤ 1)")===old);
  const prefix="theorem two_incoming_two_eleven_three_seven_seven_impossible";
  ok("complete public declaration remains literal",old.slice(old.indexOf(prefix))===now.slice(now.indexOf(prefix)));
  ok("full14 contract retained",input.target.full_statements[0].explicit_arguments===14 && now.includes(input.target.full_statements[0].full_header+" := by"));
  ok("complete audit retained in inverse",audit===inv.unchanged_full_audit.body&&same(ident(audit),inv.unchanged_full_audit.identity));
  const h=input.target.full_statements[0].full_header;
  const ah=h.replace(prefix,"example");
  ok("audit full statement and application",audit.includes(ah+" := by")&&audit.includes(input.target.full_statements[0].audit_application));
  ok("settings unchanged",same(old.match(/^set_option .+$/gm),now.match(/^set_option .+$/gm)));
  ok("import unchanged",same(old.match(/^import .+$/gm),now.match(/^import .+$/gm)));
  ok("no warning suppression",!now.includes("set_option linter.unusedVariables false")&&!now.includes("set_option warningAsError false"));
  ok("no sorry admit or new axiom",!/\b(sorry|admit|axiom)\b/.test(now));
  ok("eight private declarations retained",same(old.match(/^private theorem \w+/gm),now.match(/^private theorem \w+/gm))&&(now.match(/^private theorem /gm)||[]).length===8);
  for(const name of names){
    const a=old.indexOf("private theorem "+name+"\n"), b=now.indexOf("private theorem "+name+"\n");
    const oe=old.indexOf("\nprivate theorem ",a+1), ne=now.indexOf("\nprivate theorem ",b+1);
    const ob=old.slice(old.indexOf(":= by",a),oe), nb=now.slice(now.indexOf(":= by",b),ne);
    ok(name+" exact tactic body",ob===nb&&ob.trim()===":= by\n  omega");
    ok(name+" no named-hx use",!/\bhx\b/.test(ob)&&!now.includes(name+" (hx :="));
  }
  const errors=[...out.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(m=>({line:+m[1],column:+m[2],message:m[3]}));
  ok("only three actual unused-variable errors",same(errors,[53,60,66].map(line=>({line,column:17,message:"unused variable `hx`"}))));
  ok("actual lines match changed binders",[53,60,66].every(n=>old.split("\n")[n-1].includes("(hx : x ≤ 18)")&&now.split("\n")[n-1].includes("(_hx : x ≤ 18)")));
  ok("actual allowed printed axioms",out.includes("depends on axioms: [propext,\n Classical.choice,\n Quot.sound]")&&!out.includes("sorryAx"));
  ok("no claimed native execution",input.actions.native===0&&input.actions.provider===0&&input.actions.refs===0);
  return {schema:"p196-native311-private-binder-independent-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",count:checks.length,checks,selected_source:ident(now),full14_audit:ident(audit),diagnostic:ident(out),runtime_effectiveness:"Not executed by this review"};
}
