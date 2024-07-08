.text

.global f

f:      xorl    %rax, %rax
        testq   %rdi, %rdi
        jle     .L4
.L3:
#@ invariant true
        addq    %rdi, %rax
        subq    $1, %rdi
        jne     .L3
        ret
.L4:    ret

# main:   pushq   %rbx
#         xorq    %rax, %rax
#         popq    %rbx
#         ret

