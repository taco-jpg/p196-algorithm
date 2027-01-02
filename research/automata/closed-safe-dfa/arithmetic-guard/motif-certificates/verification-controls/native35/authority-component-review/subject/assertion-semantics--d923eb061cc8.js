function checkNative35ProviderAuthorityBranch(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});
 for(const k of ["actual192","actual195","native34_adoption","authority_block"]){const w=d[k];eq("Whole exact "+k,H.textPin(w.raw),w.pin);if(w.data)eq("Parsed exact "+k,JSON.parse(w.raw),w.data);}
 const label="First192 complete provider rows literal plus three exact source/type-qualified object rows";
 const pattern=/    require\(providers35\["schema"\][\s\S]*?"First192 complete provider rows literal plus three exact source\/type-qualified object rows"\)/g;
 const ms=[...d.authority_block.raw.matchAll(pattern)];if(ms.length!==1)throw Error("One exact emitted Python assertion required");
 const block=ms[0][0],suffix=',\n        "'+label+'")';
 if(!block.endsWith(suffix))throw Error("Exact emitted assertion label");
 const predicate=block.slice("    require(".length,-suffix.length);
 const baseline={actual192:d.actual192.pin,actual195:d.actual195.pin,native34_adoption:d.native34_adoption.pin,current1130:d.current1130.pin};
 const env={providers35:d.actual195.data,providers33:d.actual192.data,adoption34:d.native34_adoption.data,m:d.manifest?.data??{baseline},EXPECTED_COUNTS:d.manifest?.data?.counts??d.expected_counts};
 for(const [k,v]of Object.entries(baseline))eq("Actual manifest authority "+k,env.m.baseline[k],v);
 function value(raw){
  const s=raw.trim();if(/^"(?:[^"\\]|\\.)*"$/.test(s))return JSON.parse(s);if(/^\d+$/.test(s))return Number(s);
  const j=s.match(/^json\.loads\(r"""([\s\S]*)"""\)$/);if(j)return JSON.parse(j[1]);
  const len=s.match(/^len\(([\s\S]*)\)$/);if(len){const v=value(len[1]);if(!Array.isArray(v)&&typeof v!=="string")throw Error("Exact sequence length");return v.length;}
  if(s==='sum(row["object"]["bytes"] for row in providers35["providers"])')return env.providers35.providers.reduce((n,r)=>{if(!Number.isSafeInteger(r.object.bytes))throw Error("Exact integral byte count");return n+r.object.bytes;},0);
  const dict=s.match(/^\{"(prior192|prior189)":(providers33\["binary_full_readback"\]),"native34":(adoption34\["binary_full_readback"\])\}$/);
  if(dict)return{[dict[1]]:value(dict[2]),native34:value(dict[3])};
  const ref=s.match(/^([A-Za-z_][A-Za-z_0-9]*)([\s\S]*)$/);if(!ref||!Object.prototype.hasOwnProperty.call(env,ref[1]))throw Error("Unsupported bounded exact Python data expression "+s);
  let v=env[ref[1]],rest=ref[2];
  while(rest){
   const k=rest.match(/^\[("(?:[^"\\]|\\.)*")\]/);if(k){const key=JSON.parse(k[1]);if(!Object.prototype.hasOwnProperty.call(v,key))throw Error("Missing exact selector "+key);v=v[key];rest=rest.slice(k[0].length);continue;}
   const sl=rest.match(/^\[([0-9]*):([0-9]*)\]/);if(sl){if(!Array.isArray(v))throw Error("Array slice required");v=v.slice(sl[1]?+sl[1]:0,sl[2]?+sl[2]:undefined);rest=rest.slice(sl[0].length);continue;}
   throw Error("Unsupported selector "+rest);
  }
  return v;
 }
 function evaluate(p){
  const clauses=p.split(/\s+and\s+/);
  if(clauses.length!==12)throw Error("Exact twelve-conjunct provider assertion required");
  const rows=clauses.map((expression,index)=>{const parts=expression.split(/\s+==\s+/);if(parts.length!==2)throw Error("Equality-only data branch");const l=value(parts[0]),r=value(parts[1]);return{index,expression,left_value:H.textPin(JSON.stringify(l)),right_value:H.textPin(JSON.stringify(r)),equal:H.equal(l,r)};});
  return{predicate:p,predicate_pin:H.textPin(p),conjuncts:rows,value:rows.every(x=>x.equal),false_conjuncts:rows.filter(x=>!x.equal).map(x=>x.index)};
 }
 const actual=evaluate(predicate),wrongText=predicate.replace('{"prior192":providers33','{"prior189":providers33');
 eq("Exactly one outer-key negative control",predicate.split('{"prior192":providers33').length-1,1);
 const negative=evaluate(wrongText);
 eq("Exact emitted complete Python assertion true",actual.value,true);eq("No actual false conjuncts",actual.false_conjuncts,[]);
 eq("Wrong prior189 outer key rejected",negative.value,false);eq("Only final custody conjunct fails",negative.false_conjuncts,[11]);
 for(let i=0;i<11;i++)eq("Unaffected exact conjunct "+i,actual.conjuncts[i],negative.conjuncts[i]);
 eq("Current actual outer keys",Object.keys(env.providers35.binary_full_readback),["prior192","native34"]);
 eq("Retained historical inner keys",Object.keys(env.providers33.binary_full_readback),["prior189","native32"]);
 eq("Nested earlier custody unchanged",env.providers35.binary_full_readback.prior192,env.providers33.binary_full_readback);
 const findings=checks.filter(x=>!x.pass);
 return{schema:"P196_NATIVE35_ACTUAL_PROVIDER_ASSERTION_SEMANTICS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_EXACT_CURRENT_ASSERTION_TRUE_WRONG_OUTER_KEY_FALSE",subject:{authority_block:d.authority_block.pin,actual192:d.actual192.pin,actual195:d.actual195.pin,adoption34:d.native34_adoption.pin,manifest:d.manifest?.pin??null},comparisons:checks.length,findings,checks,actual,negative_control:negative,method:"The complete emitted Python require predicate is extracted verbatim. Its twelve equality conjuncts are evaluated with bounded pure JSON semantics for complete dictionary/list equality, exact key access and array slices, len, integer sum and json.loads. Unsupported expressions fail. The single wrong outer key is a negative control over the same complete predicate and actual documents. No Python/controller/native invocation.",execution:{native:0,source:0,type:0,provider:0,observer:0,adopter:0,original_endpoints:0,publisher:0,refs:0}};
}