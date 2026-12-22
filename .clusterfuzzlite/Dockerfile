# ClusterFuzzLite build image (plan §7 step 6): the OSS-Fuzz Rust builder, pinned by digest in
# PINS.md, with this repository and the pinned W3C test suite for the seed corpus.
FROM gcr.io/oss-fuzz-base/base-builder-rust@sha256:541705229a909aa61d989856bd20f69229b593ab1d8cf298dddb02e1f7a8ba13
COPY . $SRC/pruvo
WORKDIR $SRC/pruvo
# Outside the repository's directory, in case the action mounts the checkout over it.
RUN scripts/fetch-xmlts.sh && mv oracle/xmlts $SRC/xmlts
COPY .clusterfuzzlite/build.sh $SRC/
