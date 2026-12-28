// Unexecuted exact source/data/API reproducer; nothing runs on import.
export async function reproduce(fetchBlob) {
 const inputPin={"bytes":599219,"sha256":"c9e2cfcbbf2bf24b722cb6aa4fa8e0473754fcca7f5dbc65a3c1d91609f12b93","git_blob":"2c7070153fdd460d8911836411605d70f2e1c1b0","genuine_create":true,"full_readback":true,"reader":387};
 const checkerPin={"bytes":30235,"sha256":"ecea67f16aaad99f8472ab561af73b3a7fd13f917a7277c0fe7b1fec73013b0c","git_blob":"898a5b7c04c8f60b124c7c85d81791753aaf4bfa","genuine_create":true,"full_readback":true,"reader":387};
 const reportPin={"bytes":805296,"sha256":"76eabf8f5852477dc409b7ea9ccd18520772884cd5f68e15b01d333326547ab1","git_blob":"710455a37ef58bfbee50868d6ed72d71f7c2c7e1","genuine_create":true,"full_readback":true,"reader":387};
 const [inputRaw,checkerRaw]=await Promise.all([fetchBlob(inputPin.git_blob),fetchBlob(checkerPin.git_blob)]);
 const input=JSON.parse(inputRaw); const {H,U}=new Function(input.files.utilities.raw+';return{H,U};')();
 const samePin=(s,p)=>{const q=H.textPin(s);return ['git_blob','bytes','sha256'].every(k=>q[k]===p[k]);};
 if(!samePin(inputRaw,inputPin)||!samePin(checkerRaw,checkerPin))throw Error('Input/checker exact pin mismatch');
 const report=new Function(checkerRaw+';return review;')()(input,H,U);
 const reportRaw=JSON.stringify(report,null,2)+'\n';
 if(!samePin(reportRaw,reportPin))throw Error('Selected report differs');
 return {report,reportRaw,pin:reportPin};
}
