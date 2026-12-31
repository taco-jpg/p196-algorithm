/* Static author text/hash checks only. No Python, script, source, provider, controller, workflow, original evidence GET or ref invocation. */
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

function checkRecovery64(inputs){
const old=inputs.oldScript,s=inputs.script,ow=inputs.oldWorkflow,w=inputs.workflow,t=JSON.parse(inputs.template),v=JSON.parse(inputs.inverse);
const rows=[],chk=(id,ok,detail)=>rows.push({id,ok:!!ok,...(!ok?{detail}:{} )}),pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const [label,text,p]of[["old script",old,v.script.before],["new script",s,v.script.after],["old workflow",ow,v.workflow.before],["new workflow",w,v.workflow.after],["template",inputs.template,v.template.after]])chk(label+" identity",same(textPin(text),pin(p)));
function forward(text,edits){for(const e of edits){chk("forward count "+e.label,text.split(e.old).length-1===e.count);text=text.split(e.old).join(e.new);}return text;}
function reverse(text,edits){for(const e of [...edits].reverse()){chk("reverse count "+e.label,text.split(e.new).length-1===e.count);text=text.split(e.new).join(e.old);}return text;}
chk("whole script forward",forward(old,v.script.ordered_edits)===s);chk("whole script reverse",reverse(s,v.script.ordered_edits)===old);
chk("whole workflow forward",forward(ow,v.workflow.ordered_edits)===w);chk("whole workflow reverse",reverse(w,v.workflow.ordered_edits)===ow);
chk("whole script before embedded",v.script.before_text===old);chk("whole script after embedded",v.script.after_text===s);chk("whole workflow before embedded",v.workflow.before_text===ow);chk("whole workflow after embedded",v.workflow.after_text===w);
function sections(x){const m=[...x.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)],out={};const end=x.indexOf('if __name__=="__main__":');for(let i=0;i<m.length;i++)out[m[i][1]]=x.slice(m[i].index,i+1<m.length?m[i+1].index:end>=0?end:x.length).trimEnd()+"\n";return out;}
const before=sections(old),after=sections(s);for(const [n,b]of Object.entries(before))if(n!=="main")chk("unchanged historical section "+n,after[n]===b);
chk("only one added top-level helper",same(Object.keys(after).filter(x=>!(x in before)),["download_job_log"]));
chk("unchanged entrypoint",s.slice(s.indexOf('if __name__=="__main__":'))===old.slice(old.indexOf('if __name__=="__main__":')));
const fixed={REPO:'"taco-jpg/p196-algorithm"',RUN:"52899638109",JOB:"163771010839",HEAD:'"de643e2ee28598ec1c566d301696a7cda7c55a25"',ARTIFACT:"18302819255",SIZE:"31382091",DIGEST:'"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"',MAX_JOB_LOG_BYTES:"67108864"};
for(const[k,val]of Object.entries(fixed))chk("exact constant "+k,s.split("\n").includes(k+"="+val));
for(const x of ["Native63","native63","NATIVE63","52891594902","163744663204","18299661850"])chk("no obsolete current literal "+x,!s.includes(x));
chk("disabled template",t.status==="DISABLED_PREPARATION_TEMPLATE"&&t.expected_parent===null&&t.independent_peer===null);
chk("template current source",same(t.script,pin(v.script.after)));chk("template current workflow",same(t.workflow,pin(v.workflow.after)));
chk("template original bindings",t.original_run===52899638109&&t.original_job===163771010839&&t.original_head==="de643e2ee28598ec1c566d301696a7cda7c55a25"&&t.original_run_attempt===1);
chk("template archive bindings",t.artifact_id===18302819255&&t.artifact_bytes===31382091&&t.artifact_sha256==="ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e");
chk("unknown original source count",t.original_source_invocations===null);
chk("recovery zero execution policy",t.source_invocations===0&&t.provider_invocations===0&&t.ref_updates_by_recovery===0);
chk("checkout-free bootstrap",!w.includes("actions/checkout")&&w.includes("without repository checkout"));
chk("attempt-one workflow",w.includes("if: github.run_attempt == 1"));
chk("permissions",w.includes("contents: write")&&w.includes("actions: read"));
chk("25-minute workflow bound",w.includes("timeout-minutes: 25"));
chk("bootstrap length",w.includes("len(data) == "+t.script.bytes));
chk("bootstrap SHA256",w.includes('hashlib.sha256(data).hexdigest() == "'+t.script.sha256+'"'));
chk("bootstrap Git SHA",w.includes("hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\\0' + data).hexdigest() == blob"));
chk("exact script twice",w.split(t.script.git_blob).length-1===2);
chk("exclusive local creation",w.includes("open('recover_original.py', 'xb')"));
chk("artifact validation unchanged",after.download===before.download);
chk("one artifact download call",s.split("data=download()").length-1===1);
chk("one original job-log call",s.split("job_log_raw,job_log_capture=download_job_log()").length-1===1);
chk("log after all archive members",s.indexOf("job_log_raw,job_log_capture=download_job_log()")>s.indexOf('if basename=="SOURCE_CONSUMED.json": consumed.append(item.filename)'));
chk("log signed request strips token",after.download_job_log.includes("urllib.request.urlopen(urllib.request.Request(parsed.geturl()),timeout=180)"));
chk("log bound plus sentinel",after.download_job_log.includes("response.read(MAX_JOB_LOG_BYTES+1)")&&after.download_job_log.includes('capture["status"]="UNAVAILABLE_SIZE_BOUND_EXCEEDED"'));
chk("log no empty full claim",after.download_job_log.includes('capture["status"]="UNAVAILABLE_EMPTY_RESPONSE"'));
chk("log explicit failure",after.download_job_log.includes('capture["status"]="UNAVAILABLE_REQUEST_FAILED"')&&after.download_job_log.includes('return None,capture'));
chk("log content length check",after.download_job_log.includes('int(declared)==len(data)'));
chk("log failure metadata excludes URL",!after.download_job_log.includes("str(exc)")&&!after.download_job_log.includes('capture["url"]'));
chk("log report preserved",s.includes('metadata["ORIGINAL_JOB_LOG_CAPTURE.json"]=preserve("metadata/ORIGINAL_JOB_LOG_CAPTURE.json",serial(job_log_capture))'));
chk("full-log state follows blob",s.indexOf('job_log_capture["blob"]=preserve("logs/ORIGINAL_JOB.log",job_log_raw)')<s.indexOf('job_log_capture["full_log_preserved"]=True'));
chk("absent batch stays unknown",s.includes('statuses=dict(collections.Counter(r.get("status","MISSING_STATUS") for r in original_results)) if isinstance(original_results,list) else None')&&s.includes('uninvoked_count=len(original_uninvoked) if isinstance(original_uninvoked,list) else None'));
chk("summary log reference",s.includes('"original_job_log":job_log_capture'));
chk("directory metadata preserved in full ZIP",s.includes('archive_pin=preserve("archive/NATIVE64_ORIGINAL.zip",data)'));
chk("every file member preserved",s.includes('raw=reader.read(item)')&&s.includes('p=preserve("members/"+item.filename,raw)'));
chk("archive member bounds",s.includes("0<len(members)<=20000")&&s.includes("<=536870912"));
chk("safe member names",s.includes('".." not in path.parts')&&s.includes('str(path)==name and name not in names'));
chk("member encryption and symlink guard",s.includes('not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16)'));
chk("immutable blob response checked",after.put===before.put&&s.includes('value["sha"]==p["git_blob"]'));
chk("single control child",s.includes('len(diff["files"])==1')&&s.includes('diff["files"][0]["filename"]==CONTROL'));
chk("no ref mutation endpoint",!s.includes('"/git/refs')&&!s.includes('method="PATCH"')&&!s.includes('method="PUT"')&&!s.includes('method="DELETE"'));
chk("no compiler or process launch",!/\b(subprocess|Popen|os\.system|exec\(|eval\(|compile\()/.test(s));
chk("only detached tree and commit",s.includes('api("/git/trees"')&&s.includes('api("/git/commits",')&&s.includes('"ref_updates":0'));
chk("no archive extraction",!/\.(extract|extractall)\(/.test(s));
return {rows,count:rows.length,failed:rows.filter(x=>!x.ok).length,failures:rows.filter(x=>!x.ok),preserved_sections:Object.keys(before).filter(x=>x!=="main"),added_sections:["download_job_log"]};
}
