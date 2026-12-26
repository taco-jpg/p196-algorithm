function recover(previousText, receiptsText) {
  const state = JSON.parse(previousText);
  state.current_checkpoint_version = 147;
  state.latest_v147 = JSON.parse(receiptsText);
  return JSON.stringify(state, null, 2) + "\n";
}
