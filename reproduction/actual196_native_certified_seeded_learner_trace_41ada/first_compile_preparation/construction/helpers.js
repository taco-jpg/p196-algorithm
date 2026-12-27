function makeCertifiedPreparation(load,store,H){
 const C=load("CST:config"),D=load("CST:donor");
 const raw=k=>{const v=load("CST:raw:"+k);if(typeof v!=="string")throw Error("Missing exact raw "+k);return v;};
 const json=k=>JSON.parse(raw(k));
 const need=(x,m)=>{if(!x)throw Error(m);};
 const pin=v=>H.pinText(v);
 const put=(path,value,isRaw=false)=>{const text=isRaw?value:JSON.stringify(value,null,2)+"\n";const p={path,...pin(text)};store("CST:new:"+path,text);const m=load("CST:newPins")||{};m[path]=p;store("CST:newPins",m);return p;};
 const alias=(path,p,origin)=>{const a=load("CST:aliases")||{};a[path]={path,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob,origin};store("CST:aliases",a);return a[path];};
 const check=(id,ok,actual,expected)=>{const rows=load("CST:newChecks")||[];rows.push({id,pass:!!ok,actual,expected});store("CST:newChecks",rows);if(!ok)throw Error(id);};
 const replace=(s,from,to,count)=>{need(from!==to,"Distinct literal edit");const n=s.split(from).length-1;need(n===count,"Literal count "+from+" expected "+count+" observed "+n);return s.split(from).join(to);};
 return {C,D,raw,json,need,pin,put,alias,check,replace,clone:x=>JSON.parse(JSON.stringify(x))};
}return makeCertifiedPreparation;