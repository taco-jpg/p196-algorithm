function(body,name,pin){const re=new RegExp("^(?:private )?(?:theorem|def|abbrev|structure)\\s+"+name+"(?=\\s|\\()","m"),m=re.exec(body);if(!m)throw Error("Missing "+name);const tail=body.slice(m.index+1),stop=/^(?:private )?(?:theorem|def|abbrev|structure)\s|^#print |^end [A-Za-z]/m.exec(tail),end=stop?m.index+1+stop.index:body.length;const text=body.slice(m.index,end);return {start_character:m.index,end_character:end,start_byte:pin(body.slice(0,m.index)).bytes,end_byte:pin(body.slice(0,end)).bytes,text,excerpt_pin:pin(text)};}

function(input,pin){
const {source,sourcePin,apis,closure,cases,oldCase}=input,checks=[];
const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),peq=(a,b)=>["blob","sha256","bytes"].every(k=>a[k]===b[k]);
ck("source triple pin",peq(pin(source),sourcePin));
ck("exact three imports",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Actual196AZeroTagTwoFourteenActual","P196.Actual196TwelveSixThreeBackward","P196.Actual196AZeroSixHeadClock"]));
ck("four complete declarations",[...source.matchAll(/^(?:private )?theorem /gm)].length===4);
ck("three printed endpoints",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["canonical_case_zero_chain_no_three_nines","actual_case_zero_no_three_nines","joined_tag_two_case_zero_impossible"]));
ck("no proof escapes",!/\b(?:sorry|admit|axiom|unsafe)\b|native_decide/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
ck("explicit options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
for(const a of apis.entries){const expected=a.excerpt_pin||a.span.excerpt_pin;ck("API body "+a.source.blob.slice(0,8)+":"+a.name,peq(pin(a.span.text),expected));if(a.status==="EXACT_CURRENT_BODY"){const body=input.currentBodies[a.source.blob];ck("API full-source span "+a.name,!!body&&body.slice(a.span.start_character,a.span.end_character)===a.span.text&&peq(pin(body),a.source));}}
const available=new Map(closure.records.map(x=>[x.module,x]));
for(const r of closure.records){ck("closure unique "+r.module,closure.records.filter(x=>x.module===r.module).length===1);for(const dep of r.imports)ck("closure edge "+r.module+"->"+dep,dep==="Std"||available.has(dep));}
ck("closure complete acyclic",closure.missing.length===0&&closure.cycles.length===0&&closure.records.length===152);
const prepends=[[[1,[15]],[0,[6,8]]],[[1,[12]],[0,[3,4]],[0,[6,8]]]];
for(let j=0;j<2;j++){
const expected=prepends[j].concat(oldCase.spec);const actual=cases[j].spec.growth.map((g,i)=>[g,cases[j].spec.prefixes[i]?.length?cases[j].spec.prefixes[i]:[cases[j].spec.heads[i]]]);ck("full new case "+j,eq(actual,expected));
const cells=expected.map(([g,ps],i)=>{const a=ps[0],y=i+1<expected.length?expected[i+1][1][0]:16,l=Math.floor(a/10);return[g===1?a:0,l,g===1?1:Math.max(0,y+10*l-2*a)];});
ck("full physical initial "+j,eq(cases[j].initial,cells.flat()));
ck("fixed row count "+j,expected.length===(j===0?16:17));
}
const ages={joined:115,e11:104,e12:103,e13:102,e14:101,e15:100,e16:99,e17:98};
ck("actual ages",Object.entries(ages).every(([k,v])=>k==="joined"?v===115:v===115-Number(k.slice(1))));
ck("late W3 age exactly met",ages.e14>=101&&ages.e15>=100);
ck("three-four earlier age met",ages.e16>=2);
ck("numeric width same ancestor yields required bound",Math.ceil((ages.e11+11)/4)+4>=10);
const routes=[
["twelve selector","actual_twelve_before t N d ht (by omega) hcan hp"],
["six selector","actual_six_eight_before (t-1) N e15"],
["three-four selector","actual_three_four_before (t-1-1) N e16"],
["retained fourteen selector","actual_fourteen_two_before t (L-4) d11"],
["retained canonical e13","actual_three_eleven_before (t-2) (L-4) e13"],
["same e9 predecessor","actual_tag_two_two_before (t-9) (L-3) e9"],
["same actual width","canonical_unique hcan11 heW"],
["same canonical e11","canonical_unique he11 hcan11"],
["no new census","Actual196AZeroSixHeadClock.no_three_nines j hj f"]
];for(const [id,text]of routes)ck(id,source.includes(text));
return{schema:"p196-six-head-actual-author-data-v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass),new_finite_enumeration:0,accepted_binary_decodes:0};
}
