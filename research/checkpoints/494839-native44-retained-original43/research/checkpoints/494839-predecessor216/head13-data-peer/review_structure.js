function review(I,H){
const checks=[];function C(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
const pin=x=>H.pin(x),same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
for(const[k,v]of Object.entries(I.sources))C("whole:"+k,same(pin(v.text),v.pin),v.pin);
const old=I.sources.original.text,now=I.sources.current.text,cover=I.sources.cover.text;
function decls(text){const tag=pin(text).git_blob.slice(0,8),ms=Array.from(text.matchAll(/^(private )?def (\w+) : ([^\n]+) :=\n/gm));return ms.map((m,i)=>{const start=m.index,end=i+1<ms.length?ms[i+1].index:text.indexOf("\nend ",start),full=text.slice(start,end).trimEnd(),sep=" :=\n",j=full.indexOf(sep);const d={name:m[2],private:!!m[1],type:full.slice(0,j),separator:sep,body:full.slice(j+sep.length),full,start,end:start+full.length};C("split:"+tag+":"+d.name,d.type+sep+d.body===full);return d;});}
const a=decls(old),b=decls(now),pub=b.filter(d=>!d.private),helpers=b.filter(d=>d.private),map=Object.fromEntries(b.map(d=>[d.name,d]));
C("declaration-counts",a.length===4&&pub.length===4&&helpers.length===264);
C("header",old.slice(0,a[0].start)===now.slice(0,b[0].start));C("trailer",old.slice(a.at(-1).end)===now.slice(b.at(-1).end));
for(const pattern of[/^import .+$/gm,/^set_option .+$/gm])C("header-lines:"+pattern,JSON.stringify(old.match(pattern))===JSON.stringify(now.match(pattern)));
C("no-heartbeat-change",!/^set_option maxHeartbeats /m.test(now));C("no-prints",!/^#print /m.test(now)&&!/^#print /m.test(old));
C("ordinary-defs",!/\b(?:sorry|admit|axiom|opaque|unsafe|noncomputable)\b/.test(now));
a.forEach((d,i)=>{C("public-name:"+i,d.name===pub[i].name);C("public-type:"+d.name,d.type===pub[i].type);if(i)C("public-exact:"+d.name,d.full===pub[i].full);});
C("helper-names",helpers.every((d,i)=>d.name==="forced24_0Piece"+String(i).padStart(3,"0")));
function parse(body,label){let pos=0,ts=[],m;const re=/\s*(\.empty|\.node|forced24_0Piece\d{3}|[()[\],]|\d+)/y;while(pos<body.length){re.lastIndex=pos;m=re.exec(body);if(!m){if(/^\s*$/.test(body.slice(pos)))break;throw Error("token:"+label);}ts.push(m[1]);pos=re.lastIndex;}let i=0;function E(x){if(ts[i++]!==x)throw Error("syntax:"+label);}function T(){if(ts[i]===".empty"){i++;return{kind:"empty"};}if(/^forced24_0Piece\d{3}$/.test(ts[i]??""))return{kind:"ref",name:ts[i++]};E("(");E(".node");const left=T();E("[");const row=[];while(ts[i]!=="]"){if(row.length)E(",");if(!/^\d+$/.test(ts[i]??""))throw Error("row:"+label);row.push(Number(ts[i++]));}E("]");const right=T();E(")");return{kind:"node",left,row,right};}const t=T();C("grammar:"+label,i===ts.length);return t;}
const trees=Object.fromEntries(b.filter(d=>d.type.endsWith(": PrefixTree")).map(d=>[d.name,parse(d.body,d.name)])),original=Object.fromEntries(a.filter(d=>d.type.endsWith(": PrefixTree")).map(d=>[d.name,parse(d.body,"old:"+d.name)]));
function stats(t){if(t.kind==="empty")return{nodes:0,refs:[]};if(t.kind==="ref")return{nodes:0,refs:[t.name]};const l=stats(t.left),r=stats(t.right);return{nodes:1+l.nodes+r.nodes,refs:[...l.refs,...r.refs]};}
for(const d of helpers){const t=stats(trees[d.name]);C("typed:"+d.name,d.type==="private def "+d.name+" : PrefixTree");C("bound:"+d.name,t.nodes<=31,{local_nodes:t.nodes});C("order:"+d.name,t.refs.every(n=>map[n]?.private&&map[n].start<d.start),t.refs);}
C("root7",stats(trees.forced24_0Tree).nodes===7);
const memo=new Map(),uses={};function expand(name,stack=[]){if(memo.has(name))return memo.get(name);C("acyclic:"+name,!stack.includes(name));const d=map[name],s=d.body.trim().replace(/\bforced24_0Piece\d{3}\b/g,n=>{uses[n]=(uses[n]??0)+1;C("ref-before:"+name+":"+n,map[n]?.start<d.start);return expand(n,[...stack,name]);});memo.set(name,s);return s;}
const x=expand("forced24_0Tree");C("expanded-exact",x===a[0].body.trim(),{original:pin(a[0].body.trim()),current:pin(x)});
C("264-used-once",Object.keys(uses).length===264&&Object.values(uses).every(n=>n===1));
function expanded(t){return t.kind==="ref"?expanded(trees[t.name]):t.kind==="empty"?t:{kind:"node",row:t.row,left:expanded(t.left),right:expanded(t.right)};}
function compare(x,y,label,path=""){C("shape:"+label+":"+path,x.kind===y.kind);if(x.kind==="empty")return[];C("row:"+label+":"+path,JSON.stringify(x.row)===JSON.stringify(y.row));return[...compare(x.left,y.left,label,path+"L"),x.row,...compare(x.right,y.right,label,path+"R")];}
const rows={};for(const n of["forced24_0Tree","forced24_1Tree"]){const r=compare(original[n],expanded(trees[n]),n);rows[n]={count:r.length,ordered_rows:pin(JSON.stringify(r)+"\n")};}
C("4504",rows.forced24_0Tree.count===4504);C("1571",rows.forced24_1Tree.count===1571);
C("members-body",I.sources.membership.text.includes("def members : PrefixTree → List (List Nat)\n  | .empty => []\n  | .node left value right => members left ++ [value] ++ members right"));
C("At0",map.forced24_0At.body.trim()==="members forced24_0Tree");C("At1",map.forced24_1At.body.trim()==="members forced24_1Tree");
C("cover-whole",I.sources.cover.pin.git_blob==="264253b7588b9f458950a9e7e0db65d7d444795d");
C("cover6prints",JSON.stringify(Array.from(cover.matchAll(/^#print axioms (.+)$/gm),m=>m[1]))===JSON.stringify(["head_counts","source_projection_check","source_prefix_mem","head_step24","packed_zero_carry24","caps_forced24_code0_head25_cover"]));
C("cover-input",cover.includes("Terminal22Selected16Fresh.forced24_0At.all"));C("cover-entry",cover.includes("(hsrc : (rows.getD (b+24) []).take 15∈\n      Terminal22Selected16Fresh.forced24_0At)"));C("cover-option",cover.includes("set_option maxHeartbeats 8000000"));
const R=JSON.parse(I.sources.result.text),A=JSON.parse(I.sources.authentication.text),ss=R.subjects;
C("original2",ss.length===2);C("original-failed",ss[0].status==="OFFICIAL_COMPILE_FAILED"&&ss[0].source_git_blob===I.sources.original.pin.git_blob);C("cover-blocked",ss[1].status==="BLOCKED_BY_FAILED_SUBJECT"&&ss[1].source_git_blob===I.sources.cover.pin.git_blob);
C("1200s",ss[0].execution.wall_limit_seconds===1200);C("6GiB",ss[0].execution.address_space_limit_bytes===6442450944);C("rc1",ss[0].execution.returncode===1);C("stdout",same(ss[0].execution.stdout,I.sources.stdout.pin));
C("whnf",I.sources.stdout.text.includes(":10:174171: error: (deterministic) timeout at \u0060whnf\u0060, maximum number of heartbeats (200000) has been reached"));C("unknown-after",I.sources.stdout.text.includes(":13:10: error: unknown identifier 'forced24_0Tree'"));
C("auth-counts",A.counts.successful===0&&A.counts.source_invocations===1&&A.counts.blocked===1&&A.counts.new_object_envelopes===0&&A.counts.accepted_print_reports===0);
return{schema:"p196-head13-data-factor-independent-static-v1",status:"SOURCE_COMPARISON_PASS_NATIVE_PENDING",checks,passed:checks.length,failed:[],rows,helper_count:264,local_nodes_bound:31,public_root_nodes:7,query_calls:0,physical_predicate_calls:0,native_calls:0};
}
