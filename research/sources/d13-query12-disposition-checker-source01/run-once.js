function runDispositionFormatterOnce(){
const key="query12_parent_disposition_format01",resultKey="p196_query12_disposition_first_result01",errorKey="p196_query12_disposition_first_error01";
const guard=load(key);
if(!guard||guard.status!=="CONSUMED_BEFORE_BODY"||guard.body_invocations!==0)throw Error("Guard not pristine");
for(const k of [resultKey,resultKey+"_text",errorKey])if(load(k)!==undefined)throw Error("Prior original result "+k);
const hash=eval("("+load("p196_hash_utf8_function")+")");
const code=load("p196_query12_disposition_formatter_text"),id=hash(code);
if(id.sha256!=="06252fd17333e93660b316c5e76e2717e8fd6c476eaa56bc7f04f3fe6a4e7333"||id.bytes!==7949)throw Error("Formatter source mismatch");
const raw={};for(const[k,p]of Object.entries({"query12":{"blob":"34e51feeb460308d24487d4054d88c1c344cd030","sha256":"37bcc9f0300649e541d84b2d3bb8c0bb4e36c276331588da1dbeaab2b05d3f63","bytes":930382},"tuple":{"blob":"037f6ba5b2e6211c85397e58a3989311f5892c8c","sha256":"7bd032079849852b843ab3f0bd79a721b09edc6b2bedd122e2a3b6727d4dd543","bytes":1770643},"savedSix":{"blob":"642a5de5fa93045b2b7ec841391702f179562c58","sha256":"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42","bytes":1412837},"base159":{"blob":"172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","sha256":"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","bytes":9570},"linked":{"blob":"516770f523e3cbcaf18b43a600824b3c0092077f","sha256":"74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8","bytes":1356314}})){const text=load("p196_query12_disposition_input_"+k+"_text"),h=hash(text);if(h.sha256!==p.sha256||h.bytes!==p.bytes)throw Error("Input binding "+k);raw[k]=text;}
guard.status="BODY_ENTERED";guard.body_invocations=1;guard.started_at=new Date().toISOString();store(key,guard);
const start=Date.now();
try{
 const fn=eval("("+code+")"),r=fn(raw,hash),text=JSON.stringify(r,null,2)+"\n",pin=hash(text);
 store(resultKey,r);store(resultKey+"_text",text);store(resultKey+"_identity",pin);
 guard.status="RETURNED";guard.elapsed_ms=Date.now()-start;guard.result_identity=pin;guard.returned=1;
 guard.within_limits=guard.elapsed_ms<=15000&&pin.bytes<=8388608&&r.modules.every(m=>m.identity.bytes<=2097152);
 store(key,guard);
 if(!guard.within_limits)throw Error("Result returned outside limits; preserve it without rerunning");
 return{status:r.status,identity:pin,elapsed_ms:guard.elapsed_ms,counts:r.counts};
}catch(e){store(errorKey,{error:String(e),at:new Date().toISOString()});guard.status="RETURNED_ERROR";guard.error=String(e);store(key,guard);throw e;}
}