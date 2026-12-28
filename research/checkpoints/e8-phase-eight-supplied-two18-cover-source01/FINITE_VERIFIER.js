function verifySuppliedTwo18Finite({source,laterEvaluator,earlierEvaluator,laterSaved,earlierSaved}){
  const checks=[],check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
  const clockSection=source.slice(source.indexOf("private def clockPair"),source.indexOf("private def tenPair"));
  const parsedClock=[];for(const m of clockSection.matchAll(/\(a=(\d+) ∧ \(([^)]+)\)\)/g))for(const b of m[2].matchAll(/b=(\d+)/g))parsedClock.push([+m[1],+b[1]]);
  const tenSection=source.slice(source.indexOf("private def tenPair"),source.indexOf("private theorem clock_cover_0"));
  const parsedTen=[...tenSection.matchAll(/\(a=(\d+) ∧ b=(\d+)\)/g)].map(m=>[+m[1],+m[2]]);
  const key=p=>p.join(","),clockSet=new Set(parsedClock.map(key)),tenSet=new Set(parsedTen.map(key));
  check("clock table has exactly63 distinct pairs",parsedClock.length===63&&clockSet.size===63);
  check("ten table has exactly10 distinct pairs",parsedTen.length===10&&tenSet.size===10);
  const hi=(q,t)=>{const h=[0,0,0,0,t];for(let i=3;i>=0;i--)h[i]=Math.floor((q[i]+h[i+1])/10);return h;};
  const lo=(q,t)=>{const l=[t];for(let i=0;i<4;i++)l.push(Math.floor((q[i]+l[i])/10));return l;};
  const step=(p,b,l0,q,t)=>{const h=hi(q,t),l=lo(q,l0);return q.map((x,i)=>(x+l[i])%10+(p===0?((i===0?b:q[i-1])+h[i])%10:(x+h[i+1])%10));};
  const crop=(q,t)=>{const h=hi(q,t),l=lo(q,0);return[1,2,3].map(i=>(q[i]+l[i])%10+(q[i]+h[i+1])%10);};
  const ok=(u,q,t)=>{const a=q[0],h=hi(q,t)[1];
    switch(u){case 8:return a<=7||(10<=a&&a<=16);
      case 9:return(a<=3&&h===0)||(4<=a&&a<=7&&h===1);
      case 11:return([1,3].includes(a)&&h===0)||([5,7].includes(a)&&h===1);
      case 13:return(a===3&&h===0)||(a===7&&h===1);
      case 15:return a===7&&h===1;default:return true;}};
  const memo=new Map();
  const survives=(fuel,u,q)=>{const k=[fuel,u,...q].join(",");if(memo.has(k))return memo.get(k);
    const ans=[0,1].some(t=>ok(u,q,t)&&(fuel===0||survives(fuel-1,u+1,step(u%2,0,u%2,q,t))));memo.set(k,ans);return ans;};
  const laterPairs=[],laterRows=[];
  for(let a=0;a<19;a++){let bits="";for(let b=0;b<19;b++){const good=survives(7,8,[a,b,18,18]);bits+=good?"1":"0";if(good)laterPairs.push([a,b]);check("clock certificate "+a+","+b,!good||clockSet.has(key([a,b])),{a,b,survives:good});}
    laterRows.push({a,b_domain:[0,18],truth_bits:bits});
    check("clock Lean certificate fixed "+a,source.includes(`private theorem clock_cover_${a} :\n    ∀ b : Fin 19, survives 7 8 (${a},b.val,18,18)=true →\n      clockPair ${a} b.val=true := by decide`));
  }
  const earlyPairs=new Set(),intersection=new Set(),earlyRows=[];
  for(let v=3;v<=18;v++){let earlyBits="",intersectionBits="",counterexamples=0;
    for(let u=0;u<19;u++)for(let x=0;x<19;x++)for(let t6=0;t6<2;t6++)for(let t7=0;t7<2;t7++){
      const q=step(0,9,1,[0,v,u,x],t6),r=crop(q,t7),e=q[0]===10&&hi(q,t7)[1]===0&&r[2]===18,c=clockSet.has(key(r.slice(0,2)));
      earlyBits+=e?"1":"0";intersectionBits+=e&&c?"1":"0";
      if(e)earlyPairs.add(key(r.slice(0,2)));if(e&&c){intersection.add(key(r.slice(0,2)));if(!tenSet.has(key(r.slice(0,2))))counterexamples++;}
    }
    check("early Lean certificate fixed "+v,source.includes(`private theorem early_cover_${v} :`)&&source.includes(`earlyOK ${v} u.val x.val tail6.val tail7.val=true →`));
    check("early complete bounded domain "+v,earlyBits.length===1444&&intersectionBits.length===1444&&counterexamples===0,{v,assignments:1444,counterexamples});
    earlyRows.push({v,order:"u0..18,x0..18,tail6=0,1,tail7=0,1",assignments:1444,early_bits:earlyBits,intersection_bits:intersectionBits});
  }
  const sort=xs=>xs.map(key).sort(),oldLate=eval("("+laterEvaluator+")")(),oldEarly=eval("("+earlierEvaluator+")")();
  check("independent recursive later set equals saved map evaluator",JSON.stringify(sort(laterPairs))===JSON.stringify(sort(oldLate.pairs.map(x=>[x.a,x.b]))));
  check("independent early set equals saved evaluator",JSON.stringify([...earlyPairs].sort())===JSON.stringify(sort(oldEarly.pairs.map(x=>[x.a,x.b]))));
  check("saved full late result unchanged",JSON.stringify(oldLate)===JSON.stringify(laterSaved));
  check("saved full early result unchanged",JSON.stringify(oldEarly)===JSON.stringify(earlierSaved));
  check("complete intersection is exactly ten",JSON.stringify([...intersection].sort())===JSON.stringify([...tenSet].sort()));
  check("no first3 or12 in complete intersection",[...intersection].every(p=>![3,12].includes(+p.split(",")[0])));
  check("separate Late elimination removes only15,16",[...tenSet].filter(p=>p!=="15,16").length===9);
  return{schema:"p196.phase8.two18.finite-certificate-verification.v1",status:"PASS_FINITE_ARITHMETIC_ONLY_LEAN_UNCOMPILED",
    checked_later_inputs:361,checked_earlier_inputs:23104,memoized_clock_states:memo.size,
    later_pairs:laterPairs,early_pair_count:earlyPairs.size,ten_pairs:parsedTen,
    nine_pairs:parsedTen.filter(([a,b])=>a!==15||b!==16),later_rows:laterRows,early_rows:earlyRows,
    checks,passed:checks.length,failed:checks.filter(x=>!x.pass).length,
    scope:"Finite arithmetic only. Actual returning-trace transport is the separate Lean proof. No local-path realization or new native acceptance."};
}
