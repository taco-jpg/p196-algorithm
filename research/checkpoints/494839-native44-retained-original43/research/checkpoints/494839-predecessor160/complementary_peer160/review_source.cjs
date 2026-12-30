function reviewComplementary(I,H,extract) {
 const checks=[],segments=[],transforms=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const all=[I.subject,I.author_api,I.author_manifest,I.author_argument,I.author_transform,I.template,...I.sources];
 for(const r of all)check("complete input pin "+r.pin.git_blob,same(H.pin(r.text),r.pin));
 const source=I.subject.text,A=I.author_api.value,ownNames=["zero_ten_preimage_unique","fourteen_zero_zero_preimage_unique","caps_six_zero_ten_preimage","caps_fourteen_zero_zero_preimage"];
 const records=[...A.declarations,...A.called_project_declarations],sourceMap=new Map(I.sources.map(r=>[r.pin.git_blob,r]));
 sourceMap.set(I.subject.pin.git_blob,I.subject);
 for(const r of records){
  const file=sourceMap.get(r.source.git_blob);check("exact record source "+r.name,!!file&&same(file.pin,r.source));
  const d=extract(file.text,r.name);
  check("full declaration "+r.name,d.full===r.full);
  check("complete type "+r.name,d.type===r.type);
  check("separator token "+r.name,d.separator.trim()===r.separator.trim());
  check("complete body "+r.name,d.body===r.body);
  check("complete source reconstruction "+r.name,r.type+d.separator+r.body===r.full);
  for(const key of ["full","type","body"])check(key+" fingerprint "+r.name,same(H.pin(r[key]),r[key+"_pin"]));
  segments.push({module:file.module||I.author_manifest.value.module,...d,source:file.pin,full_pin:H.pin(d.full),type_pin:H.pin(d.type),body_pin:H.pin(d.body)});
 }
 check("four complete own declarations",same(A.declarations.map(r=>r.name),ownNames));
 check("two complete called declarations",A.called_project_declarations.length===2);
 check("let-return conclusion preserved",A.called_project_declarations[0].type.includes("let Q :=")&&A.called_project_declarations[0].type.endsWith("c).getD 11 0=y"));
 const supplemental=[];
 for(const [mod,name] of [["P196.W20ScalarT240.JointPhysical","highCarry"],["P196.W20ScalarT240.ExceptionalPrefix","partialRaw"],["P196.W20ScalarT240.Spec","capsB"],["P196.W20ScalarT240.Spec","norm"]]){
  const f=I.sources.find(s=>s.module===mod),d=extract(f.text,name);
  check("supplement full "+name,f.text.slice(d.source_offset,d.source_offset+d.full.length)===d.full);
  check("supplement split "+name,d.type+d.separator+d.body===d.full);
  supplemental.push({module:mod,source:f.pin,...d,full_pin:H.pin(d.full),type_pin:H.pin(d.type),body_pin:H.pin(d.body)});
 }
 const T=I.author_transform.value,template=extract(I.template.text,T.template_declaration).full;
 check("template exact pin",same(T.source_template,I.template.pin));
 check("new exact pin",same(T.new_source,I.subject.pin));
 for(const tr of T.transform){
  let current=template;const ops=[];
  for(const op of tr.operations){
   const before=current,occ=current.split(op.old).length-1;
   check("forward occurrence "+tr.tag+"/"+op.old,occ===op.occurrences);
   current=current.split(op.old).join(op.new);
   ops.push({...op,before,after:current,before_pin:H.pin(before),after_pin:H.pin(current)});
  }
  const target=tr.tag==="six_zero_ten"?ownNames[2]:ownNames[3];
  check("whole wrapper forward "+tr.tag,current===extract(source,target).full);
  for(const op of [...ops].reverse()){
   check("whole inverse successor "+tr.tag,current===op.after);
   check("inverse occurrence "+tr.tag+"/"+op.new,current.split(op.new).length-1===op.occurrences);
   current=current.split(op.new).join(op.old);
   check("actual inverse predecessor "+tr.tag,current===op.before);
  }
  check("whole wrapper inverse "+tr.tag,current===template);
  transforms.push({tag:tr.tag,target,operations:ops,reconstructed_template_pin:H.pin(current)});
 }
 const arithmetic=A.declarations.slice(0,2);
 for(const d of arithmetic){
  check("symbolic omega body "+d.name,d.body==="by\n  omega");
  for(const p of ["(ha : a<19)","(hd : d<19)","(hc : c<2)"])check("bounded "+d.name+"/"+p,d.type.includes(p));
 }
 check("six-zero-ten exact arithmetic",
  arithmetic[0].type.includes("(hK : (a+(d+c)/10)/10=0)")&&arithmetic[0].type.includes("(hx : a%10+(a+(d+c)/10)%10=0)")&&arithmetic[0].type.includes("(hy : (d+a/10)%10+(d+c)%10=10)")&&arithmetic[0].type.endsWith("a=0 ∧ d=5 ∧ c=0"));
 check("fourteen-zero-zero exact arithmetic",
  arithmetic[1].type.includes("(hK : (a+(d+c)/10)/10=1)")&&arithmetic[1].type.includes("(hx : (a+1)%10+(a+(d+c)/10)%10=0)")&&arithmetic[1].type.includes("(hy : (d+(a+1)/10)%10+(d+c)%10=0)")&&arithmetic[1].type.endsWith("a=9 ∧ d=9 ∧ c=1"));
 for(const [name,V,K,x,y,a,d,c] of [[ownNames[2],6,0,0,10,0,5,0],[ownNames[3],14,1,0,0,9,9,1]]){
  const r=extract(source,name);
  check("actual width12 "+name,r.type.includes("(hw12 : 12≤width)"));
  check("actual same-prefix "+name,r.type.includes("take 10=[9,5,13,6,8,7,9,13,12,"+V+"]"));
  check("actual same-carry "+name,r.type.includes("10="+K+")"));
  check("actual source result "+name,r.type.includes("take 12=[9,5,13,6,8,7,9,13,12,"+V+","+a+","+d+"]")&&r.type.endsWith("[]) 12="+c));
  check("actual exact formula "+name,r.body.includes("incoming_twelfth_output_formula "+V+" a d c"));
  check("actual existing incoming "+name,r.body.includes("width rows hc b hb hw12 "+V+" h21"));
  check("actual same-quotient equality "+name,r.body.includes("(carry10.symm.trans hK) (first.trans hx) (second.trans hy)"));
  check("actual fixed prefix and actual inward "+name,r.body.endsWith("exact ⟨fixed,hcEq⟩"));
  check("no future-row premise "+name,!/h27|h36|tree|preimage_list|saved|future/.test(r.type));
 }
 const imports=source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
 check("exact direct import",same(imports,["P196.W20ScalarT240.Terminal21IncomingTwoColumnActual"]));
 check("explicit carry namespace",source.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport"));
 check("no forbidden theorem escape",!(/\b(?:sorry|admit|unsafe|native_decide|by_contra)\b|^axiom\s/m.test(source)));
 check("no formula enumeration",!source.includes("decide +kernel")&&!source.includes("native_decide"));
 check("all public prints exact",same(source.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>"W20ScalarT240.Terminal22ThirdColumnComplementaryPreimages."+l.slice(14)),I.author_manifest.value.printed_declarations));
 for(const r of I.closure.records){
  check("unique closure "+r.module,I.closure.records.filter(x=>x.module===r.module).length===1);
  for(const d of r.imports)if(d.startsWith("P196."))check("resolved "+r.module+" -> "+d,I.closure.records.some(x=>x.module===d));
 }
 check("87-module closure",I.closure.records.length===87);
 check("83 preserved originals",I.closure.records.filter(r=>r.status==="ORIGINAL_QUALIFICATION_PRESERVED").length===83);
 check("three pending dependencies preserved",I.closure.records.filter(r=>r.status==="NATIVE195_ORIGINAL_OUTCOME_UNOBSERVED").length===3);
 check("no invocation",Object.entries(I.execution).filter(([k])=>k!=="source_review").every(([,v])=>v===0));
 return {schema:"p196-third-column-complementary-independent-comparison-v1",status:"SOURCE_MATH_API_REVIEW_PASS_NATIVE_PENDING",subject:I.subject.pin,checks,segments,supplemental,whole_wrapper_transforms:transforms,summary:{checks:checks.length,passed:checks.filter(x=>x.pass).length,own_declarations:4,called_apis:2,supplemental_declarations:4,whole_forward_and_inverse_wrappers:2,closure:I.closure.counts},execution:I.execution};
}
