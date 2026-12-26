function recover(previousText, receiptsText) {
  const state = JSON.parse(previousText);
  state.current_checkpoint_version = 150;
  state.latest_v150 = JSON.parse(receiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
