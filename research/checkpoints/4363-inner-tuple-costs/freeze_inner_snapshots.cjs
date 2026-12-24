'use strict';
// Read-only extraction via the existing unpack; no build/slice/propagate call.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const root=__dirname,input=process.argv[2];
if(!input)throw Error('Pass the exact original input directory.');
const hash=b=>crypto.createHash('sha256').update(b).digest('hex');
const pins={
 'paired-frontier.json':'b9496a35ea3046716709bea5e5fab30de1532dc65f5f8fd6a712264492d9844f',
 'paired-search.js':'6b49d0e0e3151cee7634fa4cc4a7062294c77f9c62cccc0d6f70e31f4d326178',
 'row-support.js':'ac7883b99ed70d109098750b6d312241d53d8567d4924a866d9f02cdab429fd9',
 'csp.js':'e37f3b7eabcf820f108a4e2d68255529f9ef9348586747bda933c7f918ab3610'
};
for(const [file,pin]of Object.entries(pins))if(hash(fs.readFileSync(path.join(root,file)))!==pin)throw Error('Changed '+file);
const raw=fs.readFileSync(path.join(input,'cdcl-model.json'));
if(hash(raw)!=='f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58')throw Error('Changed model');
const model=JSON.parse(raw),saved=JSON.parse(fs.readFileSync(path.join(root,'paired-frontier.json')));
const state=require('./paired-search.js').unpack(saved);
if(JSON.stringify(model.dom)!==JSON.stringify(state.rootDomains))throw Error('Root masks differ');
const project=domains=>model.X.map(row=>row.slice(18,22).map(v=>domains[v]));
const snapshots=[{name:'root',masks:project(state.rootDomains)}];
state.stack.forEach((f,i)=>snapshots.push({name:'frame'+i,frame:i,branch_variable:f.v,
 next:f.next,values:f.values,masks:project(f.domains)}));
const result={classification:'FROZEN MASK EXTRACTION ONLY; NO SEARCH OR PROPAGATION',
 archive_commit:'78cd3c9cd9c5133d743ef1934547c9212242af65',pins,
 cursor_nodes:saved.nodes,cursor_failures:saved.failures,frames:state.stack.length,
 coordinate_order:['w','y','z','x'],columns:[18,19,20,21],snapshots,
 source_sha256:hash(fs.readFileSync(__filename)),
 limitations:['Frame masks are saved parent domains; completed regions are not reinterpreted.',
 'No native learned state is represented. Original files are read-only.']};
const dest=path.join(root,'frozen-inner-snapshots.json'),data=JSON.stringify(result)+'\n';
if(fs.existsSync(dest)&&fs.readFileSync(dest,'utf8')!==data)throw Error('Refuse changed extraction');
fs.writeFileSync(dest,data);
console.log(JSON.stringify({snapshots:snapshots.length,frames:state.stack.length,bytes:Buffer.byteLength(data),sha256:hash(Buffer.from(data)),source_sha256:result.source_sha256}));
