const fs=require('fs'),path=require('path'),crypto=require('crypto');
const D=__dirname, donor='/workspace/scratch/41adaf5a294f/factored_repair3_postcustody_independent/review_saved_raw_headers.cjs';
const before=fs.readFileSync(donor,'utf8');let current=before;
const replacements=[
 ['factored_repair3_preintake_independent','finite_label_preintake_independent'],
 ['p196-factored-repair3-','p196-native-finite-label-'],
 ['factored_lookup_key_meaning_repair3_ops/original52023920197','finite_label_first_compile_preparation/original52024834390'],
 ['bytes: 43270','bytes: 1058394'],
 ['9928cdedfb0e96efbf247ed064a6f01b2dc79a2c0a6fa62f939ed931dfc3aa27','17aa80edde612546da337584081a17422a5df56b486191c78b5fb4e64bb0dbf5'],
 ['e913f2015149f9d36f2637700fe938092c11310f','3a0c611714e239d055b0c6caa77364bcc5c9b198'],
 ['bytes: 3303','bytes: 3342'],
 ['630b0a65b854ad637422c341a3fd7d47ac4934a1cbe39eb7f57c25dbfbf837ed','197cf4b690d32a288700a7caed5f56222d6f5d5c076a96f90aafdd5f8371c907'],
 ['0dedbd8fbe4f81bac84d88f5d41f21f4f33dc6a1','144872630ccbf41c96b92523b63dfe47ba3d6cfa'],
 ['bytes: 2638','bytes: 2988'],
 ['ebd017579927eb3a6250573bc4393b6c2c291d33405ba9ef38e8590d8d5010f6','30c4b9a0089ced121a47e33d5a2a8ced42da50b3f666a7d80c08240693409f7f'],
 ['580620d1df908e4e219b70a8b643ce7febd69e0e','7864284dc2aeef85a4f4ffa264c0745fa95ba8bb'],
 ['bytes: 4753','bytes: 4665'],
 ['12cd8cacc5ddf81a748574245e267fd85895e222c5ee5eaf5470255a527f1c43','b532c4abfb42b3034509ce690fb88bb5cc22f5d66738f5bc6e2b997c28714bb8'],
 ['f73ff089beaa52a88c0dd2cde1a9ce1afb261b6a','117f7384f3dac3b76020170dc4ba23154c0fc8fd'],
 ['4c4418e7bac23b94fa0faaf375191f3cf3467c6e','218e4c05cfd6772bfda918f5a5902e241dc9bdb4'],
 ['b5ca33124c90be65746b0b3ea3a76370a1ce0f1f','35e60cf0b944e07bb457b5d02d547bf05b61676e'],
 ['efb7a612ca0c1ac8643e7f84bdea4ead66916546','d0c784e1eb7e4fb126e0e6e4b172f88f73915cdd'],
 ['59735a1934f501ee12930950d48e6e230da79356','34b13e26563567bdb189e2388ef16b036ac35bd3'],
 [", 2233]);",", 2277]);"],
 ['0cafa5a2646356b9a20c724747aa748c89eb46c0','a569643555fb8d2b26b9f5efa4a4d0c28b4bf0fa'],
 ['PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR3_ACTUAL_ORIGINAL_DECODER_BINDING','PASS_NATIVE_FINITE_LABEL_AGREEMENT_ACTUAL_ORIGINAL_DECODER_BINDING'],
 ['fixed_roles: 23','fixed_roles: 37'],
 ['maximum_file_bytes: 2097152','maximum_file_bytes: 4194304'],
 ['maximum_total_bytes: 8388608','maximum_total_bytes: 16777216'],
 ['adopted_preintake_comparisons: 77','adopted_preintake_comparisons: 83'],
 ['adopted_source_comparisons: 1914','adopted_source_comparisons: 1810'],
 ['reproduction/actual196_profile_factored_numeric_correspondence_41ada/reviews/independent_repair3_postcustody_52023920197','reproduction/actual196_native_finite_label_agreement_41ada/reviews/independent_postcustody_52024834390'],
 ["!['custody_commit.json', 'custody_directory.json'].includes(n)","!['custody_commit.json', 'custody_directory.json', 'original_request_dispatched.json'].includes(n)"]
];
const edits=[];for(const[from,to]of replacements){const count=current.split(from).length-1;if(count<1)throw Error('Missing exact donor text: '+from);current=current.split(from).join(to);edits.push({from,to,count});}
let inverse=current;for(const e of [...edits].reverse())inverse=inverse.split(e.to).join(e.from);if(inverse!==before)throw Error('New reader text inverse mismatch');
const pin=s=>{const b=Buffer.from(s);return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')};};
fs.mkdirSync(path.join(D,'packet'),{recursive:true});fs.writeFileSync(path.join(D,'review_saved_raw_headers.cjs'),current);
fs.writeFileSync(path.join(D,'packet','reader_source_derivation.json'),JSON.stringify({schema:'p196-new-metadata-reader-exact-text-derivation-v1',donor_file:donor,donor:pin(before),derived_file:'review_saved_raw_headers.cjs',derived:pin(current),edits,exact_forward:true,exact_inverse:true,donor_invocations:0,old_comparisons_replayed:0,source_decoder_compiler_calls:0,scope:'Only new finite-label saved-raw identities, current scope, and metadata paths are bound. The prior reader was read as inert text only.'},null,2)+'\n');
fs.copyFileSync(__filename,path.join(D,'packet','derive_current_reader.cjs'));
console.log(JSON.stringify({operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),derived:pin(current),donor_invocations:0}));
