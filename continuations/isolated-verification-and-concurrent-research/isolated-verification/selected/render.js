return function render(X,H) {
  const need=(x,s)=>{if(!x)throw Error(s);}, eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=x=>H.pin(x), parse=x=>JSON.parse(x), now=new Date(X.now);
  need(Number.isFinite(+now),"Explicit current UTC");
  need(pin(X.workflow_before).git_blob==="05d518a209d3fe9cc3097d6a263eb4d59cc0c2bd","Exact reviewed workflow template");
  const templatePins={SOURCE:"a6e4e2666c9d679630fe656de0bed0b0caff88dc",INPUT:"2820249301354043e5d701044938de18612aabc0",AUTHORITY:"cd2171cd1d039022e6646f701f7b098cd3ed1d2e"};
  for(const [role,sha] of Object.entries(templatePins))need(pin(X.templates[role]).git_blob===sha,"Exact "+role+" template");
  const template=Object.fromEntries(Object.entries(X.templates).map(([k,v])=>[k,parse(v)]));
  const genuine=Object.fromEntries(Object.entries(X.genuine).map(([k,v])=>[k,parse(v)]));
  const allowed={SOURCE:["status","SOURCE_packet","independent_review","issued_at"],INPUT:["status","issued_at"],AUTHORITY:["enabled","source_review","input_review","ownership_receipts","not_before","expires_at"]};
  for(const role of ["SOURCE","INPUT","AUTHORITY"]){
    const before=template[role],after=genuine[role];
    need(eq(Object.keys(before).sort(),Object.keys(after).sort()),"Exact "+role+" keys");
    for(const k of Object.keys(before))if(!allowed[role].includes(k))need(eq(before[k],after[k]),"Literal "+role+"/"+k);
  }
  need(genuine.SOURCE.status==="PASS_SOURCE"&&genuine.INPUT.status==="PASS_INPUT"&&genuine.AUTHORITY.enabled===true,"Genuine enabled control state");
  need(eq(genuine.SOURCE.SOURCE_packet,X.current_SOURCE_pin)&&eq(genuine.SOURCE.independent_review,X.independent_review_pin),"Current approved SOURCE and peer");
  const pins=Object.fromEntries(Object.entries(X.genuine).map(([k,v])=>[k,pin(v)]));
  need(eq(genuine.AUTHORITY.source_review,pins.SOURCE)&&eq(genuine.AUTHORITY.input_review,pins.INPUT),"Authority whole control identities");
  const auth=genuine.AUTHORITY,start=new Date(auth.not_before),end=new Date(auth.expires_at);
  need(Number.isFinite(+start)&&Number.isFinite(+end)&&start<=now&&now<end&&end-start>0&&end-start<=7*3600000,"Fresh finite grant");
  need(eq(Object.keys(auth.ownership_receipts).sort(),Object.keys(auth.ownership_fences).sort()),"Exact three receipt roles");
  for(const r of Object.values(auth.ownership_receipts))need(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob)&&/^[0-9a-f]{64}$/.test(r.sha256),"Whole current ownership receipt");
  let result=X.workflow_before;
  const spans=[];
  for(const role of ["SOURCE","INPUT","AUTHORITY"]){
    const old="__ROOT_"+role+"_SHA256__",replacement=pins[role].sha256,at=result.indexOf(old);
    need(at>=0&&result.indexOf(old,at+old.length)<0,"One exact workflow token");
    spans.push({role,offset_utf8:H.utf8(result.slice(0,at)).length,before:old,after:replacement});
    result=result.slice(0,at)+replacement+result.slice(at+old.length);
  }
  let inverse=result;
  for(let i=spans.length-1;i>=0;i--){
    const s=spans[i],at=inverse.indexOf(s.after);
    need(at>=0&&inverse.indexOf(s.after,at+s.after.length)<0,"Unique control digest inverse");
    inverse=inverse.slice(0,at)+s.before+inverse.slice(at+s.after.length);
  }
  need(inverse===X.workflow_before,"Whole workflow inverse");
  return {workflow:{before:pin(X.workflow_before),after:pin(result),complete_before_utf8:X.workflow_before,complete_after_utf8:result,spans},control_pins:pins,controls:X.genuine,controller:null,authority_issued_by_this_function:false};
};