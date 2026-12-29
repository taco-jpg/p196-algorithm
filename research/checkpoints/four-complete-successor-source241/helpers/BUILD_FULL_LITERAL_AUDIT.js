function literalDeclaration(text,name){
  const token="theorem "+name, start=text.indexOf(token);
  if(start<0||text.indexOf(token,start+token.length)>=0)throw Error("nonunique literal "+name);
  const end=text.indexOf(":= by",start);if(end<0)throw Error("missing proof");
  const chunk=text.slice(start,end);let depth=0,colon=-1;
  for(let p=token.length;p<chunk.length;p++){const c=chunk[p];if(c==="("||c==="["||c==="{")depth++;if(c===")"||c==="]"||c==="}")depth--;if(depth<0)throw Error("negative header depth");if(c===":"&&depth===0){colon=p;break;}}
  if(colon<0)throw Error("missing result colon");return{header:chunk.slice(0,colon),result:chunk.slice(colon+1).trim()};
}
function stripOuter(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function outerAnd(s){s=stripOuter(s);let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("missing outer conjunction");}
function replaceFree(s,map){for(const name of Object.keys(map))if(new RegExp("(?:∀|∃)\\s*"+name+"\\b").test(s))throw Error("binder capture "+name);return s.replace(/\b(i|small|base)\b/g,n=>Object.hasOwn(map,n)?map[n]:n);}
function app(f,...args){return args.reduce((a,x)=>"("+a+" "+x+")",f);}
function buildAudit(audit232,audit231,audit240){
  const old=literalDeclaration(audit232,"literal_same_small_low110_seven_reduction");
  const finite=literalDeclaration(audit231,"literal_same_small_four_low011_finite_support");
  const middle=literalDeclaration(audit240,"literal_same_four_middle_low011_support");
  const parent=outerAnd(old.result)[0],j="(i + 1)";
  const matched=b=>"("+app("P",j)+" = ("+b+" + (9 * "+app("carry","P","(W - "+j+")")+"))) ∧ ("+app("carry","P","("+j+" + 1)")+" = "+app("carry","P","(W - "+j+")")+")";
  const matchedWrapped=b=>"("+matched(b)+")";
  const range="(∃ returnedBase, ((3 ≤ returnedBase) ∧ ((returnedBase ≤ 5) ∧ ("+matchedWrapped("returnedBase")+" ∧ ("+app("U",j)+" = (1 + returnedBase))))))";
  const finiteAt=replaceFree(finite.result,{i:j,small:"3"});
  const middle4=replaceFree(middle.result,{i:j,base:"4"});
  const middle5=replaceFree(middle.result,{i:j,base:"5"});
  const branch=(b,u,body)=>"("+matchedWrapped(b)+" ∧ (("+app("U",j)+" = "+u+") ∧ ("+body+")))";
  const branches="("+branch("3","4",finiteAt)+" ∨ ("+branch("4","5",middle4)+" ∨ "+branch("5","6",middle5)+"))";
  const T=app("nextColumns","U","L"),R=app("nextColumns",T,"L"),Q=app("nextColumns",R,"L");
  const result="("+parent+" ∧ (("+app(Q,"i")+" = 4) → ("+range+" ∧ "+branches+")))";
  const header=old.header.replace("literal_same_small_low110_seven_reduction","literal_same_small_low110_four_complete_successor");
  const prologue="import OneEightLow111FourCompleteSuccessor\n\nnamespace P196.Research.OneEightLow111FourCompleteSuccessorAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneEightLow111FourCompleteSuccessor\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n";
  const audit=prologue+header+":\n    "+result+" := by\n  exact same_small_low110_four_complete_successor\n    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state\n\n#check literal_same_small_low110_four_complete_successor\n#print axioms literal_same_small_low110_four_complete_successor\n\nend P196.Research.OneEightLow111FourCompleteSuccessorAudit\n";
  return{audit,components:{header,parent,range,finiteAt,middle4,middle5,branches,result},preserved:{parent:parent===outerAnd(old.result)[0],literal_header:header.replace("literal_same_small_low110_four_complete_successor","literal_same_small_low110_seven_reduction")===old.header}};
}
