function auditPhase36SplitStructure(data, build) {
  const checks=[];const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const map=Object.fromEntries(build.files.map(f=>[f.path,f]));
  const numeric=(a,b)=>{for(let i=0;i<a.length;i++){if(a[i]!==b[i])return a[i]-b[i];}return 0;};
  const root="Terminal31N12Phase36Split";
  const seed=data.early[5].states.filter(q=>q[4]!==13&&q[4]!==15);
  check("lateSeeds-filter-exact",eq(seed,data.late_bad_fifth[0].states),{rows:seed.length});
  check("early-start-106",data.early[0].states.length===106);
  check("late45-empty",data.late_bad_fifth[9].states.length===0);
  for(const [tag,stages] of [["early",data.early],["late",data.late_bad_fifth]]) {
    const cap=tag[0].toUpperCase()+tag.slice(1);
    for(const [j,st] of stages.entries()) {
      check(tag+"-sort-"+st.phase,st.states.every((q,i)=>i===0||numeric(st.states[i-1],q)<0),{rows:st.states.length});
      check(tag+"-digits-"+st.phase,st.states.every(q=>q.length===st.states[0].length&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
      if(j>0){
        const f=map[root+cap+"Tree"+st.phase+".lean.txt"];
        const body=f.text.slice(f.text.indexOf(" : PrefixTree :="),f.text.indexOf("\ndef "+tag+"At"));
        const literal=[...body.matchAll(/\[(?:\d+,)*\d+\]/g)].map(m=>JSON.parse(m[0]));
        check(tag+"-tree-literal-"+st.phase,eq(literal,st.states),{rows:literal.length});
        check(tag+"-edge-index-"+st.phase,st.edges.every(e=>e.length===3&&e[0]>=0&&e[0]<stages[j-1].states.length&&(e[1]===0||e[1]===1)&&e[2]>=0&&e[2]<st.states.length),{edges:st.edges.length});
      }
      if(j+1<stages.length){
        const f=map[root+cap+"Step"+st.phase+".lean.txt"];
        const parts=[...f.text.matchAll(/private def (part\d+) : List \(List Nat\) := (\[[^\n]+\])/g)];
        check(tag+"-partition-literal-"+st.phase,eq(parts.flatMap(p=>JSON.parse(p[2])),st.states),{parts:parts.length,rows:st.states.length});
        for(const p of parts)check(tag+"-"+st.phase+"-"+p[1],f.text.includes("treeStepClaim "+st.phase+" "+p[1]+" "+tag+"Tree"+(st.phase+1)+" (splitGuard "+(st.phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel"),{rows:JSON.parse(p[2]).length});
        const names=parts.map(p=>p[1]);
        const joined=names.reduceRight((a,n)=>a?n+" ++ ("+a+")":n,"");
        check(tag+"-partition-rfl-"+st.phase,f.text.includes(" = "+joined+" := by rfl"));
        const proof=names.reduceRight((a,n)=>a?"⟨"+n+"_step c, "+a+"⟩":n+"_step c","");
        check(tag+"-join-proof-"+st.phase,f.text.includes("  exact "+proof+"\n"));
      }
    }
  }
  for(const f of build.files)check("source-policy-"+f.path,!/\b(?:sorry|admit|axiom|native_decide)\b/.test(f.text),{imports:[...f.text.matchAll(/^import (.+)$/gm)].map(m=>m[1])});
  return{schema:"p196-phase36-split-structural-audit-v1",status:"PASS_SOURCE_AND_SAVED_DATA_ONLY",checks,counts:{checks:checks.length,sources:build.files.length,parts:build.partRecords.length,stages:build.stageRecords.length},transition_evaluations:0,Lean_invocations:0,qualification:"This checks source/data bindings and retained graph indices; kernel evaluation and actual-row adapter remain separate obligations."};
}
