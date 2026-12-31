const m=JSON.parse(files["review_inputs.json"]);
const integrity=files[m.integrity_file],hash=new Function(integrity+";return pin;")();
const bodies={};
for(const[k,name]of Object.entries(m.body_files)){
 const b=files[name],p=hash(b),e=m.pins[k];
 if(p.bytes!==e.bytes||p.sha256!==e.sha256||p.blob!==(e.blob||e.git_blob))throw Error("input pin "+k);
 bodies[k]=b;
}
return {integrity,bodies,delta:JSON.parse(files[m.delta_file]),supplier_modules:m.supplier_modules,pins:m.pins};
