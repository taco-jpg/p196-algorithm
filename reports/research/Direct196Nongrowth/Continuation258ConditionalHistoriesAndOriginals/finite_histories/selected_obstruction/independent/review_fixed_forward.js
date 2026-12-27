function reviewFixedForward(I) {
  const H=new Function(I.hash_source)();
  const checks=[];
  function ck(id,ok,detail=null){checks.push({id,passed:!!ok,detail});if(!ok)throw Error(id);}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
  for(const [name,f] of Object.entries(I.files)){
    const p=H.textPin(f.content);
    ck("exact-input-"+name,["bytes","sha256","git_blob"].every(k=>p[k]===f[k]),p);
  }
  const source=I.files.source.content,audit=I.files.audit.content;
  const data=JSON.parse(I.files.models.content);
  const valueLiteral=source.match(/def suppliedCurrentValues : List Nat :=\s*\[([0-9,]+)\]/);
  ck("literal-values-present",!!valueLiteral);
  const values=valueLiteral[1].split(",").map(BigInt);
  const start=source.indexOf("def suppliedCurrentWords : List (List Nat) :=");
  const end=source.indexOf("\ndef wordAt",start);
  const words=JSON.parse(source.slice(start,end).split(":=")[1].trim());
  const digits=n=>n.toString().split("").reverse().map(Number);
  const columns=n=>{const d=digits(n);return d.map((x,i)=>x+d[d.length-1-i]);};
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const valueOfColumns=w=>w.reduceRight((n,x)=>10n*n+BigInt(x),0n);
  const uniqueValues=[],uniqueWords=[],rows=[],allFollowers=new Set();
  let visitedSites=0;
  for(let p=0;p<data.results.length;p++)for(let t=0;t<data.results[p].targets.length;t++){
    const w=data.results[p].targets[t].witness;
    const id="p"+(p+1)+"-t"+(t+1),n=valueOfColumns(w.E);
    ck(id+"-positive-current",n>0n);
    eq(id+"-current-word-from-previous-column-sum",columns(n),w.D);
    let current=n;
    const widths=[digits(n).length],clock=[],numerals=[n.toString()];
    for(let j=0;j<7;j++){
      const rev=reverse(current),next=current+rev;
      ck(id+"-strict-step-"+j,next>current);
      clock.push(digits(next).length-digits(current).length);
      current=next; widths.push(digits(current).length); numerals.push(current.toString());
    }
    eq(id+"-first-six-clock",clock.slice(0,6),[0,0,0,1,0,0]);
    ck(id+"-seventh-nonpalindrome",current!==reverse(current),{value:current.toString(),reverse:reverse(current).toString()});
    const q=columns(BigInt(numerals[3])),L=w.D.length;
    eq(id+"-same-first-three-widths",widths.slice(0,4),[L,L,L,L]);
    const exits=[];
    for(let i=0;i<L;i++){
      visitedSites++;
      const previous=q[Math.max(0,i-1)];
      if(previous===9)allFollowers.add(q[i]);
      if(previous===9&&[10,11,14].includes(q[i]))exits.push(i);
    }
    eq(id+"-no-necessary-selected-edge",exits,[]);
    const key=n.toString();
    let k=uniqueValues.indexOf(key);
    if(k<0){k=uniqueValues.length;uniqueValues.push(key);uniqueWords.push(w.D);}
    else eq(id+"-same-value-same-word",w.D,uniqueWords[k]);
    rows.push({id,current_value:key,unique_index:k,current_width:L,Q:q,clock:clock.slice(0,6),seventh:numerals[7],seventh_reverse:reverse(current).toString(),selected_edge_candidates:exits});
  }
  eq("all-eighteen-preserved",rows.length,18);
  eq("exact-nine-value-literal-order",values.map(String),uniqueValues);
  eq("exact-nine-word-literal-order",words,uniqueWords);
  eq("Q9-followers",Array.from(allFollowers).sort((a,b)=>a-b),[0,1,3,5,12,15,18]);
  ck("single-foundation-import",source.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
  ck("no-proof-placeholder-or-untrusted-decision",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  const publicNames=Array.from(source.matchAll(/^theorem ([a-zA-Z0-9_]+)/gm),m=>m[1]);
  eq("three-public-endpoints",publicNames,["supplied_current_values_fail_seventh_palindrome","actual_seven_before_palindrome_avoids_supplied_values","supplied_current_words_have_no_selected_certificate"]);
  eq("three-full-audit-applications",(audit.match(/^example$/gm)||[]).length,3);
  eq("three-axiom-selectors",(audit.match(/^#print axioms /gm)||[]).length,3);
  for(const name of publicNames)ck("full-audit-call-"+name,audit.includes("."+name+" "));
  ck("actual-wrapper-orbit-add-direction",I.files.foundation.content.includes("theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b"));
  ck("actual-wrapper-uses-same-time",source.includes("Eq.mp (congrArg Palindrome (LychrelCertificates.orbit_add 196 t 7)) hpal"));
  ck("selected-input-keeps-complete-certificate",source.includes("k≤selected ∧ selected<L ∧ (q selected=10 ∨ q selected=11 ∨ q selected=14) ∧")&&source.includes("(∀ p, k≤p → p<selected → q p=9)"));
  return {schema:"p196.fixed18-forward-independent-review.v1",status:"DATA_AND_SOURCE_SCOPE_PASS_LEAN_UNCOMPILED",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,rows,visited_sites:visitedSites,unique_current_values:uniqueValues,unique_current_words:uniqueWords,scope:"Only these eighteen fixed histories and nine literal current values/words. Exact current integers are independently reconstructed as the base-ten sum of the supplied E column coefficients; no chosen H digit realization or prior numeric report is used. Decimal string reversal independently checks seven steps. Foundation's existing semantics connects nextColumns to the numeric columns; no new Lean execution is claimed.",source_review:"The nine finite membership cases preserve the full selected-certificate premise. The actual196 wrapper uses the existing orbit_add equality in its literal forward direction. Finite kernel decisions and full imported audit remain unexecuted.",native:0,provider_originals:0};
}